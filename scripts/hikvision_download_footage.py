#!/usr/bin/env python3
"""
Hikvision class footage downloader, with per camera timetables and breaks.

Runs without asking anything. Fill in the SETTINGS block once, then run:
    python hik_camera_schedule.py

Every camera in the CAMERAS list has a start time, an end time and up to two
break periods. Break minutes are left out of the footage. With a 09:30 to 15:40
window and a "12:10-13:10" break, each day holds 09:30 to 12:10 plus 13:10 to
15:40, and nothing from the break.

One file per camera per day:
    cctv_footage/
      cam01_Classroom-A/2026-08-03_0930-1540.mp4
      cam01_Classroom-A/2026-08-04_0930-1540.mp4
      cam03_Lab-2/2026-08-03_0930-1540.mp4
      report.csv    minutes found and missing for every camera, day and block
      log.txt       everything the script printed

Set SEPARATE_FILE_PER_BLOCK to True to get one file per teaching block instead,
such as 2026-08-03_0930-1210.mp4 and 2026-08-03_1310-1540.mp4.

Needs Python 3.8 or newer, the requests package (pip install requests),
and ffmpeg with ffprobe on PATH. Files already saved are skipped, so a rerun
continues where the last run stopped.
"""

# ============================== SETTINGS ==============================
HOST       = "192.168.220.100"      # NVR IP address only, no http:// and no /doc/page/...
PORT       = 80                     # HTTP port of the NVR web page (80 unless changed)
USE_HTTPS  = False                  # True if the web page only opens with https://
USERNAME   = "admin"                # same as the web login, case sensitive
PASSWORD   = r"your_password_here"  # keep the r before the quotes
AUTH_METHOD = "auto"                # "auto", or force one of "digest", "session", "basic"

START_DATE = "2026-08-01"           # first day, YYYY-MM-DD (included)
END_DATE   = "2026-08-10"           # last day, YYYY-MM-DD (included)
EXCLUDE    = ["Sat", "Sun"]                # days no camera records, e.g. ["Sat", "2026-08-05"]

# Timetable used by every camera that does not set its own.
# Write times in 24 hour form, so 3:40 in the afternoon is "15:40".
DEFAULT_START  = "09:30"            # classes start
DEFAULT_END    = "15:40"            # classes end
DEFAULT_BREAK1 = "12:10-13:10"      # first break, as one period. None means no break.
DEFAULT_BREAK2 = None               # second break, e.g. "10:30-10:45" or "10:30 for 15"

# Cameras to download. A plain number uses the timetable above. A dict can set
# "start", "end", "break1" and "break2" for that camera, plus days that are
# skipped for this camera alone:
#   "exclude": days off for this camera only, added to EXCLUDE above
#   "include": days this camera does record even though EXCLUDE lists them
CAMERAS = [
    1,
    3,
]
# Example of mixed timetables:
# CAMERAS = [
#     1,
#     {"channel": 2, "break2": "10:30-10:45"},
#     {"channel": 3, "start": "10:00", "end": "16:00",
#      "break1": "12:10 for 60", "break2": None},
#     {"channel": 4, "break1": None, "break2": None},     # no breaks at all
#     {"channel": 5, "exclude": ["2026-08-05", "Wed"]},    # this camera also skips these
#     {"channel": 6, "include": ["Sat"]},                  # this camera works Saturdays
# ]

SEPARATE_FILE_PER_BLOCK = False     # True saves each block as its own file
OUTPUT_DIR = "cctv_footage"
STREAM     = 1                      # 1 = main stream (full quality), 2 = sub stream
UTC_MODE   = False                  # True only if every video comes out shifted by 5:45
# =====================================================================

import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import uuid
import xml.etree.ElementTree as ET
from datetime import date, datetime, timedelta, timezone
from xml.sax.saxutils import escape

try:
    import requests
    from requests.auth import HTTPBasicAuth, HTTPDigestAuth
except ImportError:
    sys.exit("Install requests first:  pip install requests")
import urllib3
urllib3.disable_warnings()

WEEKDAYS = ["MON", "TUE", "WED", "THU", "FRI", "SAT", "SUN"]
LOG_FILE = None


def log(msg="", end="\n"):
    print(msg, end=end, flush=True)
    if LOG_FILE and end == "\n":
        with open(LOG_FILE, "a", encoding="utf-8") as f:
            f.write(f"{datetime.now():%Y-%m-%d %H:%M:%S}  {msg}\n")


# ------------------------------------------------------------ settings

def parse_hhmm(value, where):
    s = str(value).strip().upper().replace(".", ":")
    for fmt in ("%H:%M", "%H:%M:%S", "%I:%M %p", "%I:%M%p", "%I %p", "%I%p"):
        try:
            return datetime.strptime(s, fmt).time()
        except ValueError:
            pass
    sys.exit(f"{where}: cannot read the time {value!r}. Use 24 hour form like \"09:30\" or \"15:40\".")


def parse_break(value, where):
    """A break is one time period: "12:10-13:10", or a start and a length: "12:10 for 60"."""
    if value is None:
        return None
    if isinstance(value, (list, tuple)):
        if len(value) != 2:
            sys.exit(f"{where}: write the break as one period, like \"12:10-13:10\".")
        parts = [str(value[0]), str(value[1])]
    else:
        text = str(value).strip()
        if not text or text.lower() in ("none", "no", "-"):
            return None
        parts = re.split(r"\s*(?:-|\u2013|to|until|till)\s*", text, maxsplit=1, flags=re.I)
        if len(parts) == 1:
            parts = re.split(r"\s*(?:\+|for)\s*", text, maxsplit=1, flags=re.I)
        if len(parts) != 2:
            sys.exit(f"{where}: {value!r} is a single moment, not a period. Write the whole break, "
                     f"like \"12:10-13:10\", or a start and a length, like \"12:10 for 60\".")
    b0 = parse_hhmm(parts[0], where)
    tail = parts[1].strip()
    length = re.fullmatch(r"(\d+)\s*(?:m|min|mins|minute|minutes)?", tail, flags=re.I)
    if length and ":" not in tail:
        minutes = int(length.group(1))
        if minutes <= 0:
            sys.exit(f"{where}: a break has to last at least a minute.")
        b1 = (datetime.combine(date.min, b0) + timedelta(minutes=minutes)).time()
    else:
        b1 = parse_hhmm(tail, where)
    if b1 <= b0:
        sys.exit(f"{where}: the break ends at or before it starts ({parts[0]} to {parts[1]}).")
    return b0, b1


def cut_break(blocks, br):
    if not br:
        return blocks
    b0, b1 = br
    out = []
    for s, e in blocks:
        if b1 <= s or b0 >= e:
            out.append((s, e))
            continue
        if b0 > s:
            out.append((s, b0))
        if b1 < e:
            out.append((b1, e))
    return out


def load_cameras():
    """Turn CAMERAS into a list of dicts: channel, blocks, tag, exclude."""
    if not CAMERAS:
        sys.exit("CAMERAS is empty. Put at least one camera number in it.")
    cams, seen = [], set()
    for entry in CAMERAS:
        cfg = dict(entry) if isinstance(entry, dict) else {"channel": entry}
        chan = cfg.get("channel", cfg.get("ch", cfg.get("id")))
        try:
            chan = int(chan)
        except (TypeError, ValueError):
            sys.exit(f"CAMERAS has an entry without a camera number: {entry!r}")
        where = f"Camera {chan}"
        if chan in seen:
            sys.exit(f"{where} is listed twice in CAMERAS.")
        seen.add(chan)

        t0 = parse_hhmm(cfg.get("start", DEFAULT_START), where + " start")
        t1 = parse_hhmm(cfg.get("end", DEFAULT_END), where + " end")
        if t1 <= t0:
            sys.exit(f"{where}: the end time {t1:%H:%M} is not after the start time {t0:%H:%M}. "
                     f"Afternoon times are written as 13:00 to 23:59.")
        blocks = [(t0, t1)]
        for key, default in (("break1", DEFAULT_BREAK1), ("break2", DEFAULT_BREAK2)):
            br = parse_break(cfg[key] if key in cfg else default, f"{where} {key}")
            if br and (br[1] <= t0 or br[0] >= t1):
                log(f"  note: {where} {key} {br[0]:%H:%M} to {br[1]:%H:%M} falls outside "
                    f"{t0:%H:%M} to {t1:%H:%M}, so it changes nothing.")
            blocks = cut_break(blocks, br)
        if not blocks:
            sys.exit(f"{where}: the breaks cover the whole window, so there is nothing to download.")

        own = cfg.get("exclude") or []
        own = [own] if isinstance(own, str) else list(own)
        keep = cfg.get("include") or []
        keep = [keep] if isinstance(keep, str) else list(keep)
        cams.append({"channel": chan, "blocks": blocks, "tag": f"{t0:%H%M}-{t1:%H%M}",
                     "exclude": list(EXCLUDE or []) + own, "own_exclude": own, "include": keep})
    return cams


def parse_day_list(items, where):
    """Split a list of weekday names and dates into (weekday numbers, dates)."""
    wd, dates = set(), set()
    for item in items or []:
        item = str(item).strip()
        if not item:
            continue
        if item[:3].upper() in WEEKDAYS and not item[0].isdigit():
            wd.add(WEEKDAYS.index(item[:3].upper()))
        else:
            try:
                dates.add(datetime.strptime(item, "%Y-%m-%d").date())
            except ValueError:
                sys.exit(f"{where} has an entry I can't read: {item}. Use a weekday like Sat "
                         f"or a date like 2026-08-05.")
    return wd, dates


def load_days(exclude, include, where="EXCLUDE"):
    try:
        d0 = datetime.strptime(START_DATE, "%Y-%m-%d").date()
        d1 = datetime.strptime(END_DATE, "%Y-%m-%d").date()
    except ValueError as e:
        sys.exit(f"Check START_DATE and END_DATE in SETTINGS: {e}")
    if d1 < d0:
        sys.exit("END_DATE is before START_DATE.")
    skip_wd, skip_dates = parse_day_list(exclude, where)
    keep_wd, keep_dates = parse_day_list(include, where.replace("exclude", "include"))
    days, d = [], d0
    while d <= d1:
        kept = d in keep_dates or d.weekday() in keep_wd
        if kept or (d.weekday() not in skip_wd and d not in skip_dates):
            days.append(d)
        d += timedelta(days=1)
    return days


def safe(name):
    return re.sub(r"[^A-Za-z0-9_-]+", "-", name).strip("-") or "camera"


# ------------------------------------------------------------ device time

def strip_ns(root):
    for el in root.iter():
        if isinstance(el.tag, str) and "}" in el.tag:
            el.tag = el.tag.split("}", 1)[1]
    return root


def to_device(dt):
    if UTC_MODE:
        dt = dt.astimezone().astimezone(timezone.utc).replace(tzinfo=None)
    return dt


def search_time(dt):
    return to_device(dt).strftime("%Y-%m-%dT%H:%M:%SZ")


def uri_time(dt):
    return to_device(dt).strftime("%Y%m%dT%H%M%SZ")


def from_device(s):
    s = s.strip()
    dt = datetime.strptime(s[:19], "%Y-%m-%dT%H:%M:%S")
    if UTC_MODE and s.endswith("Z"):
        dt = dt.replace(tzinfo=timezone.utc).astimezone().replace(tzinfo=None)
    return dt


def clip_uri(uri, a, b):
    uri = re.sub(r"(?i)starttime=[0-9T]+Z?", "starttime=" + uri_time(a), uri)
    return re.sub(r"(?i)endtime=[0-9T]+Z?", "endtime=" + uri_time(b), uri)


# ------------------------------------------------------------ Hikvision ISAPI

class Hikvision:
    """Talks to the NVR. Logs in with Digest, Basic or the web page's session login."""

    PROBE = "/ISAPI/System/deviceInfo"

    def __init__(self, host, user, password):
        self.user, self.pw = user, password
        scheme = "https" if USE_HTTPS else "http"
        hostport = host if ":" in host else (f"{host}:{PORT}" if PORT not in (80, 443) else host)
        self.base = f"{scheme}://{hostport}"
        self.ip = host.split(":")[0]
        self.s = requests.Session()
        self.s.trust_env = False            # ignore system proxy settings for the local NVR
        self.s.verify = False               # NVRs use self-signed HTTPS certificates
        self.mode, self.chal, self.nc = None, {}, 0
        self.logged_in, self.last_beat, self.trace = False, 0.0, []
        self.login()

    # ---------------- login

    def login(self):
        try:
            r0 = self.s.get(self.base + self.PROBE, timeout=10)
        except requests.RequestException as e:
            sys.exit(f"Cannot reach {self.base}. Connect this computer to the NVR's network and run again.\n({e})")
        self._note("first contact", r0)
        self._stop_if_locked(r0, attempted=False)
        if r0.status_code == 200:
            self.mode = "none"
            return self._finish(r0)

        offered = parse_challenges(r0)
        if AUTH_METHOD != "auto":
            methods = [AUTH_METHOD]
        else:
            methods = (["digest"] if "digest" in offered else []) + \
                      (["basic"] if "basic" in offered else []) + ["session"]
        for m in methods:
            ok, r = getattr(self, "_login_" + m)(offered)
            self._note(f"{m} login", r)
            if ok:
                return self._finish(r)
            self._stop_if_locked(r)

        for line in self.trace:
            log("  " + line)
        sys.exit("Login failed with every method. Check USERNAME and PASSWORD (both are case sensitive) "
                 "and try logging in with them in the browser. Send the lines above if it still fails.")

    def _login_digest(self, offered):
        if "digest" not in offered:
            r = self.s.get(self.base + self.PROBE, timeout=10)
            offered = parse_challenges(r)
            if "digest" not in offered:
                return False, r
        self.mode, self.chal, self.nc = "digest", offered["digest"], 0
        r = self.request("GET", self.PROBE, timeout=10)
        return r.status_code == 200, r

    def _login_basic(self, offered):
        self.mode = "basic"
        r = self.request("GET", self.PROBE, timeout=10)
        return r.status_code == 200, r

    def _login_session(self, offered=None):
        self.mode = None
        try:
            r = self.s.get(self.base + "/ISAPI/Security/sessionLogin/capabilities",
                           params={"username": self.user}, timeout=10)
            cap = strip_ns(ET.fromstring(r.content))
        except (requests.RequestException, ET.ParseError):
            return False, None
        sid, challenge = cap.findtext("sessionID"), cap.findtext("challenge")
        if not sid or not challenge:
            return False, r
        iterations = int(cap.findtext("iterations") or 100)
        irreversible = (cap.findtext("isIrreversible") or "").lower() == "true"
        salt = cap.findtext("salt") or ""
        version = cap.findtext("sessionIDVersion")

        sha = lambda x: hashlib.sha256(x.encode()).hexdigest()
        if irreversible:
            pwd = sha(sha(self.user + salt + self.pw) + challenge)
            for _ in range(2, iterations):
                pwd = sha(pwd)
        else:
            pwd = sha(self.pw) + challenge
            for _ in range(1, iterations):
                pwd = sha(pwd)

        body = (f"<SessionLogin><userName>{escape(self.user)}</userName><password>{pwd}</password>"
                f"<sessionID>{sid}</sessionID><isSessionIDValidLongTerm>false</isSessionIDValidLongTerm>"
                + (f"<sessionIDVersion>{version}</sessionIDVersion>" if version else "")
                + "</SessionLogin>")
        try:
            r = self.s.post(self.base + "/ISAPI/Security/sessionLogin",
                            params={"timeStamp": int(time.time() * 1000)}, data=body.encode(), timeout=10)
            root = strip_ns(ET.fromstring(r.content))
        except (requests.RequestException, ET.ParseError):
            return False, None
        status = root.findtext(".//statusValue")
        if r.status_code != 200 or (status and status != "200"):
            return False, r
        tag = root.findtext(".//sessionTag")
        if tag:
            self.s.headers["SessionTag"] = tag
        self.mode, self.last_beat = "session", time.time()
        r = self.s.get(self.base + self.PROBE, timeout=10)
        return r.status_code == 200, r

    def _finish(self, r):
        self.logged_in = True
        info = strip_ns(ET.fromstring(r.content))
        self.name = info.findtext("deviceName") or "NVR"
        self.model = info.findtext("model") or "unknown model"
        log(f"Logged in using {self.mode} authentication")

    def _note(self, label, r):
        if r is None:
            self.trace.append(f"{label}: no answer")
            return
        www = r.headers.get("WWW-Authenticate", "-")
        body = re.sub(r"\s+", " ", r.text[:300]) if "xml" in r.headers.get("Content-Type", "") or r.text[:1] == "<" else ""
        self.trace.append(f"{label}: HTTP {r.status_code} | WWW-Authenticate: {www} | {body}")

    @staticmethod
    def _stop_if_locked(r, attempted=True):
        if r is None:
            return
        try:
            root = strip_ns(ET.fromstring(r.content))
        except ET.ParseError:
            return
        lock = (root.findtext(".//lockStatus") or "").lower()
        unlock = root.findtext(".//unlockTime") or ""
        retry = root.findtext(".//retryLoginTime") or ""
        if lock == "lock":
            mins = max(1, -(-int(unlock) // 60)) if unlock.isdigit() else 30
            sys.exit(f"The NVR has locked logins from this computer after earlier failed tries. "
                     f"Wait about {mins} minutes, then run the script again. Do not retry before that, "
                     f"each try restarts the lock.")
        if attempted and retry.isdigit():
            log(f"  The NVR allows {retry} more failed tries before it locks the account.")

    # ---------------- requests after login

    def _digest_header(self, method, uri):
        c = self.chal
        alg = c.get("algorithm", "MD5")
        a = alg.upper().replace("_", "-")
        if "SHA" in a and "256" in a:
            H = lambda x: hashlib.sha256(x.encode()).hexdigest()
        else:
            H = lambda x: hashlib.md5(x.encode()).hexdigest()
        realm, nonce = c.get("realm", ""), c.get("nonce", "")
        qops = [q.strip().lower() for q in c.get("qop", "").split(",") if q.strip()]
        self.nc += 1
        nc, cnonce = f"{self.nc:08x}", os.urandom(8).hex()
        ha1 = H(f"{self.user}:{realm}:{self.pw}")
        if a.endswith("-SESS"):
            ha1 = H(f"{ha1}:{nonce}:{cnonce}")
        ha2 = H(f"{method}:{uri}")
        if "auth" in qops:
            resp = H(f"{ha1}:{nonce}:{nc}:{cnonce}:auth:{ha2}")
            extra = f', qop=auth, nc={nc}, cnonce="{cnonce}"'
        else:
            resp, extra = H(f"{ha1}:{nonce}:{ha2}"), ""
        hdr = (f'Digest username="{self.user}", realm="{realm}", nonce="{nonce}", uri="{uri}", '
               f'algorithm={alg}, response="{resp}"{extra}')
        if "opaque" in c:
            hdr += f', opaque="{c["opaque"]}"'
        return hdr

    def heartbeat(self):
        if self.mode == "session" and time.time() - self.last_beat > 30:
            self.last_beat = time.time()
            try:
                self.s.put(self.base + "/ISAPI/Security/sessionHeartbeat", timeout=10)
            except requests.RequestException:
                pass

    def request(self, method, path, **kw):
        self.heartbeat()
        headers = dict(kw.pop("headers", None) or {})
        for attempt in range(2):
            if self.mode == "digest":
                headers["Authorization"] = self._digest_header(method, path)
            elif self.mode == "basic":
                kw["auth"] = HTTPBasicAuth(self.user, self.pw)
            r = self.s.request(method, self.base + path, headers=headers, **kw)
            if r.status_code != 401 or attempt:
                return r
            if self.mode == "digest":
                ch = parse_challenges(r).get("digest")
                stale = ch and ch.get("stale", "").lower() == "true"
                if not ch or not (stale or self.logged_in):
                    return r                      # wrong password during login: no second try
                self.chal, self.nc = ch, 0
            elif self.mode == "session" and self.logged_in:
                r.close()
                if not self._login_session()[0]:
                    return r
            else:
                return r
            r.close()
        return r

    # ---------------- recordings

    def channels(self):
        found = {}
        for path, tag in (("/ISAPI/ContentMgmt/InputProxy/channels", "InputProxyChannel"),
                          ("/ISAPI/System/Video/inputs/channels", "VideoInputChannel")):
            try:
                r = self.request("GET", path, timeout=10)
                if r.status_code != 200:
                    continue
                root = strip_ns(ET.fromstring(r.content))
            except (requests.RequestException, ET.ParseError):
                continue
            for ch in root.iter(tag):
                cid = (ch.findtext("id") or "").strip()
                if cid.isdigit() and int(cid) not in found:
                    found[int(cid)] = (ch.findtext("name") or f"Camera {cid}").strip()
        return sorted(found.items()) or [(1, "Camera 1")]

    def search(self, track, a, b):
        items, pos, sid = set(), 0, str(uuid.uuid4()).upper()
        while True:
            body = (
                '<?xml version="1.0" encoding="UTF-8"?><CMSearchDescription>'
                f"<searchID>{sid}</searchID>"
                f"<trackList><trackID>{track}</trackID></trackList>"
                f"<timeSpanList><timeSpan><startTime>{search_time(a)}</startTime>"
                f"<endTime>{search_time(b)}</endTime></timeSpan></timeSpanList>"
                f"<maxResults>50</maxResults><searchResultPostion>{pos}</searchResultPostion>"
                "<metadataList><metadataDescriptor>//recordType.meta.std-cgi.com</metadataDescriptor>"
                "</metadataList></CMSearchDescription>")
            try:
                r = self.request("POST", "/ISAPI/ContentMgmt/search", data=body.encode(), timeout=30)
                root = strip_ns(ET.fromstring(r.content))
            except (requests.RequestException, ET.ParseError) as e:
                log(f"    search failed: {e}")
                break
            got = 0
            for m in root.iter("searchMatchItem"):
                uri = m.findtext(".//playbackURI")
                st, et = m.findtext("timeSpan/startTime"), m.findtext("timeSpan/endTime")
                if uri and st and et:
                    items.add((from_device(st), from_device(et), uri.strip()))
                    got += 1
            if (root.findtext("responseStatusStrg") or "").upper() != "MORE" or got == 0:
                break
            pos += got
        return sorted(items)

    def download(self, uri, dst):
        body = ('<?xml version="1.0" encoding="UTF-8"?><downloadRequest version="1.0" '
                'xmlns="http://www.isapi.org/ver20/XMLSchema">'
                f"<playbackURI>{escape(uri)}</playbackURI></downloadRequest>").encode()
        for method in ("GET", "POST"):
            size = 0
            try:
                with self.request(method, "/ISAPI/ContentMgmt/download", data=body,
                                  stream=True, timeout=(10, 180)) as r:
                    if r.status_code != 200 or "xml" in r.headers.get("Content-Type", "").lower():
                        continue
                    with open(dst + ".part", "wb") as f:
                        for chunk in r.iter_content(1 << 20):
                            f.write(chunk)
                            size += len(chunk)
                            self.heartbeat()
                            log(f"\r      {size / 1e6:,.0f} MB", end="")
                    print()
            except requests.RequestException as e:
                log(f"      download error: {e}")
                continue
            if size > 100_000:
                os.replace(dst + ".part", dst)
                return True
        if os.path.exists(dst + ".part"):
            os.remove(dst + ".part")
        return False


def parse_challenges(r):
    """All WWW-Authenticate challenges, keyed by scheme ('digest', 'basic')."""
    raw = []
    try:
        raw = r.raw.headers.getlist("WWW-Authenticate")
    except Exception:
        pass
    if not raw and r.headers.get("WWW-Authenticate"):
        raw = [r.headers["WWW-Authenticate"]]
    out = {}
    for h in raw:
        for part in re.split(r",\s*(?=(?:Digest|Basic)\s)", h, flags=re.I):
            bits = part.strip().split(None, 1)
            if not bits:
                continue
            scheme = bits[0].lower()
            params = {}
            for k, q, v in re.findall(r'(\w+)\s*=\s*(?:"([^"]*)"|([^,\s]+))', bits[1] if len(bits) > 1 else ""):
                params[k.lower()] = q or v
            out.setdefault(scheme, params)
    return out


# ------------------------------------------------------------ ffmpeg helpers

def run(cmd):
    return subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0


def remux(src, dst):
    base = ["ffmpeg", "-y", "-fflags", "+genpts", "-i", src, "-map", "0:v:0"]
    if run(base + ["-map", "0:a?", "-c:v", "copy", "-c:a", "aac", dst]):
        return True
    return run(base + ["-c:v", "copy", "-an", dst])


def duration(path):
    out = subprocess.run(["ffprobe", "-v", "error", "-show_entries", "format=duration",
                          "-of", "default=nw=1:nk=1", path], capture_output=True, text=True)
    try:
        return float(out.stdout.strip())
    except ValueError:
        return 0.0


def cut(src, offset, length, dst):
    return run(["ffmpeg", "-y", "-ss", f"{offset:.3f}", "-i", src, "-t", f"{length:.3f}",
                "-map", "0:v:0", "-map", "0:a?", "-c", "copy",
                "-avoid_negative_ts", "make_zero", dst])


def concat(pieces, dst):
    lst = dst + ".txt"
    with open(lst, "w") as f:
        for p in pieces:
            f.write("file '" + os.path.abspath(p).replace("\\", "/") + "'\n")
    ok = run(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", lst, "-c", "copy", dst])
    os.remove(lst)
    return ok


def coverage(segs, a, b):
    total, cursor = 0.0, a
    for s, e, _ in segs:
        x, y = max(s, cursor, a), min(e, b)
        if y > x:
            total += (y - x).total_seconds()
            cursor = y
    return total


# ------------------------------------------------------------ one camera, one day

def save_by_range(cam, track, a, b, expected, tmp, out_file):
    """Ask the NVR for the whole START_TIME to END_TIME range as one file."""
    uri = (f"rtsp://{cam.ip}/Streaming/tracks/{track}/"
           f"?starttime={uri_time(a)}&endtime={uri_time(b)}")
    ps, mp4 = os.path.join(tmp, "range.ps"), os.path.join(tmp, "range.mp4")
    if not cam.download(uri, ps):
        return None
    ok = remux(ps, mp4)
    os.remove(ps)
    if not ok:
        return None
    dur = duration(mp4)
    if abs(dur - expected) <= max(120, 0.03 * expected):
        shutil.move(mp4, out_file)
        return dur
    os.remove(mp4)
    return None


def save_by_files(cam, segs, a, b, tmp, out_file):
    """Fallback: download each recording file, cut it to the window, put the day in one video."""
    clips = []
    for i, (s, e, uri) in enumerate(segs):
        ca, cb = max(s, a), min(e, b)
        if (cb - ca).total_seconds() < 1:
            continue
        log(f"    piece {ca:%H:%M:%S} to {cb:%H:%M:%S}")
        ps, mp4 = os.path.join(tmp, f"{i:03d}.ps"), os.path.join(tmp, f"{i:03d}.mp4")
        clipped = clip_uri(uri, ca, cb)
        used_clip = cam.download(clipped, ps)
        if not used_clip and (clipped == uri or not cam.download(uri, ps)):
            log("      download failed, skipping this piece")
            continue
        ok = remux(ps, mp4)
        os.remove(ps)
        if not ok:
            log("      unreadable file, skipping this piece")
            continue
        dur = duration(mp4)
        want_clip, want_full = (cb - ca).total_seconds(), (e - s).total_seconds()
        start = ca if used_clip and abs(dur - want_clip) <= abs(dur - want_full) else s
        if dur > want_full + 30 and s <= a and e < b:
            start = e - timedelta(seconds=dur)
        clips.append((start, start + timedelta(seconds=dur), mp4))

    parts, cursor = [], a
    for s, e, p in sorted(clips):
        x, y = max(s, cursor), min(e, b)
        if (y - x).total_seconds() < 1:
            continue
        parts.append((p, (x - s).total_seconds(), (y - x).total_seconds()))
        cursor = y
    pieces = []
    for i, (p, off, ln) in enumerate(parts):
        piece = os.path.join(tmp, f"cut{i:03d}.mp4")
        if cut(p, off, ln, piece):
            pieces.append(piece)
    if not pieces:
        return None
    day_file = os.path.join(tmp, "day.mp4")
    if len(pieces) == 1:
        shutil.move(pieces[0], day_file)
    elif not concat(pieces, day_file):
        return None
    shutil.move(day_file, out_file)
    return sum(p[2] for p in parts)


# ------------------------------------------------------------ one block

def fetch_block(cam, track, a, b, tmp, dest):
    """Download one teaching block into dest. Returns (seconds found, method)."""
    segs = cam.search(track, a, b)
    expected = coverage(segs, a, b)
    if expected <= 0:
        return 0.0, "none"
    shutil.rmtree(tmp, ignore_errors=True)
    os.makedirs(tmp)
    found = save_by_range(cam, track, a, b, expected, tmp, dest)
    method = "range"
    if found is None:
        found = save_by_files(cam, segs, a, b, tmp, dest)
        method = "files"
    shutil.rmtree(tmp, ignore_errors=True)
    return (found, method) if found else (0.0, "none")


# ------------------------------------------------------------ main

def main():
    global LOG_FILE
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    LOG_FILE = os.path.join(OUTPUT_DIR, "log.txt")
    for tool in ("ffmpeg", "ffprobe"):
        if not shutil.which(tool):
            sys.exit(f"{tool} was not found. Install ffmpeg and add it to PATH.")

    cams = load_cameras()
    for c in cams:
        c["days"] = load_days(c["exclude"], c["include"], f"Camera {c['channel']} exclude")
    if not any(c["days"] for c in cams):
        sys.exit("Every day in the range is excluded. Nothing to download.")

    host = HOST.strip()
    if "//" in host:
        host = host.split("//", 1)[1]
    host = host.split("/")[0]
    nvr = Hikvision(host, USERNAME.strip(), PASSWORD)
    log(f"Connected to {nvr.name} ({nvr.model})")

    names = dict(nvr.channels())
    log("Plan:")
    for c in cams:
        if c["channel"] not in names:
            log(f"  camera {c['channel']} is not on this NVR, skipping it")
            c["days"] = []
            continue
        c["name"] = names[c["channel"]]
        windows = ", ".join(f"{s:%H:%M} to {e:%H:%M}" for s, e in c["blocks"])
        minutes = sum((datetime.combine(date.min, e) - datetime.combine(date.min, s)).total_seconds()
                      for s, e in c["blocks"]) / 60
        extra = ""
        if c["own_exclude"]:
            extra += ", skipping " + ", ".join(str(x) for x in c["own_exclude"])
        if c["include"]:
            extra += ", keeping " + ", ".join(str(x) for x in c["include"])
        log(f"  camera {c['channel']} {c['name']}: {windows}  ({minutes:.0f} min a day, "
            f"{len(c['days'])} day(s){extra})")
    cams = [c for c in cams if c["days"]]
    if not cams:
        sys.exit("None of the cameras in CAMERAS exist on this NVR.")

    report = os.path.join(OUTPUT_DIR, "report.csv")
    new_report = not os.path.exists(report)
    tmp_root = os.path.join(OUTPUT_DIR, "_temp")

    with open(report, "a", newline="") as rf:
        w = csv.writer(rf)
        if new_report:
            w.writerow(["camera", "date", "weekday", "block", "found_min", "missing_min",
                        "method", "file"])
        for c in cams:
            folder = f"cam{c['channel']:02d}_{safe(c['name'])}"
            cam_dir = os.path.join(OUTPUT_DIR, folder)
            os.makedirs(cam_dir, exist_ok=True)
            track = c["channel"] * 100 + STREAM
            log(f"\n[{folder}]")

            for day in c["days"]:
                day_file = os.path.join(cam_dir, f"{day.isoformat()}_{c['tag']}.mp4")
                block_files = [os.path.join(cam_dir, f"{day.isoformat()}_{s:%H%M}-{e:%H%M}.mp4")
                               for s, e in c["blocks"]]
                targets = block_files if SEPARATE_FILE_PER_BLOCK else [day_file]
                if all(os.path.exists(p) for p in targets):
                    log(f"  {day} {day:%a}  already saved")
                    continue
                log(f"  {day} {day:%a}")

                made, rows = [], []
                for i, (s, e) in enumerate(c["blocks"]):
                    a, b = datetime.combine(day, s), datetime.combine(day, e)
                    label = f"{s:%H:%M}-{e:%H:%M}"
                    dest = block_files[i] if SEPARATE_FILE_PER_BLOCK \
                        else os.path.join(tmp_root, f"block{i}.mp4")
                    if SEPARATE_FILE_PER_BLOCK and os.path.exists(dest):
                        log(f"    block {label}  already saved")
                        continue
                    os.makedirs(tmp_root, exist_ok=True)
                    found, method = fetch_block(nvr, track, a, b,
                                                os.path.join(tmp_root, f"work{i}"), dest)
                    want = (b - a).total_seconds()
                    if found:
                        made.append(dest)
                    log(f"    block {label}  found {found / 60:.0f} of {want / 60:.0f} min")
                    rows.append([folder, day.isoformat(), f"{day:%a}", label,
                                 round(found / 60, 1), round((want - found) / 60, 1),
                                 method, os.path.basename(dest) if found else "no recording"])

                if not SEPARATE_FILE_PER_BLOCK:
                    if len(made) == 1:
                        shutil.move(made[0], day_file)
                    elif len(made) > 1 and concat(made, day_file + ".tmp.mp4"):
                        shutil.move(day_file + ".tmp.mp4", day_file)
                    name = os.path.basename(day_file) if os.path.exists(day_file) else "no recording"
                    for row in rows:
                        row[-1] = name if row[-1] != "no recording" else row[-1]
                    log(f"    saved {name}")
                shutil.rmtree(tmp_root, ignore_errors=True)
                w.writerows(rows)
                rf.flush()

    shutil.rmtree(tmp_root, ignore_errors=True)
    log(f"\nDone. Videos are in {os.path.abspath(OUTPUT_DIR)}")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        log("\nStopped. Run again and it continues from the next unsaved file.")
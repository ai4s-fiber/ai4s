import json
import os
import tempfile
import threading
import unittest
from http.cookiejar import CookieJar
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import HTTPCookieProcessor, Request, build_opener

import server


class AuthenticationTests(unittest.TestCase):
    def setUp(self):
        self.temporary_directory = tempfile.TemporaryDirectory()
        self.originals = {
            "DATABASE_PATH": server.DATABASE_PATH,
            "AUTH_REQUIRED": server.AUTH_REQUIRED,
            "AUTH_REQUIRE_HTTPS": server.AUTH_REQUIRE_HTTPS,
            "TURNSTILE_SITE_KEY": server.TURNSTILE_SITE_KEY,
            "SMTP_HOST": server.SMTP_HOST,
            "SMTP_FROM": server.SMTP_FROM,
            "verify_human_token": server.verify_human_token,
            "send_verification_email": server.send_verification_email,
        }
        self.original_pepper = os.environ.get("AUTH_PEPPER")
        self.original_turnstile_secret = os.environ.get("TURNSTILE_SECRET")
        self.sent_codes = {}
        server.DATABASE_PATH = Path(self.temporary_directory.name) / "quiz.db"
        server.AUTH_REQUIRED = True
        server.AUTH_REQUIRE_HTTPS = False
        server.TURNSTILE_SITE_KEY = "1x00000000000000000000AA"
        server.SMTP_HOST = "smtp.test"
        server.SMTP_FROM = "noreply@example.test"
        os.environ["AUTH_PEPPER"] = "test-pepper-with-at-least-thirty-two-characters"
        os.environ["TURNSTILE_SECRET"] = "turnstile-test-secret"
        server.verify_human_token = lambda token, ip: token == "human-ok"
        server.send_verification_email = lambda email, code: self.sent_codes.__setitem__(email, code)
        with server.AUTH_RATE_LOCK:
            server.AUTH_RATE_RECORDS.clear()
        server.initialise_database()
        self.httpd = server.ThreadingHTTPServer(("127.0.0.1", 0), server.QuizHandler)
        self.httpd.daemon_threads = True
        self.port = self.httpd.server_address[1]
        self.thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)
        self.thread.start()

    def tearDown(self):
        self.httpd.shutdown()
        self.httpd.server_close()
        self.thread.join(timeout=3)
        for name, value in self.originals.items():
            setattr(server, name, value)
        if self.original_pepper is None:
            os.environ.pop("AUTH_PEPPER", None)
        else:
            os.environ["AUTH_PEPPER"] = self.original_pepper
        if self.original_turnstile_secret is None:
            os.environ.pop("TURNSTILE_SECRET", None)
        else:
            os.environ["TURNSTILE_SECRET"] = self.original_turnstile_secret
        self.temporary_directory.cleanup()

    def browser(self):
        jar = CookieJar()
        return build_opener(HTTPCookieProcessor(jar)), jar

    def api(self, opener, path, method="GET", payload=None, csrf=""):
        data = None
        headers = {}
        if payload is not None:
            data = json.dumps(payload, ensure_ascii=False).encode("utf-8")
            headers["Content-Type"] = "application/json"
        if csrf:
            headers["X-CSRF-Token"] = csrf
        request = Request(f"http://127.0.0.1:{self.port}{path}", data=data, headers=headers, method=method)
        try:
            with opener.open(request, timeout=15) as response:
                return response.status, json.loads(response.read().decode("utf-8"))
        except HTTPError as error:
            return error.code, json.loads(error.read().decode("utf-8"))

    def register(self, opener, email="student@example.com", password="safe-password-2026"):
        status, requested = self.api(opener, "/api/auth/registration-code", "POST", {
            "email": email,
            "password": password,
            "passwordConfirm": password,
            "humanToken": "human-ok",
        })
        self.assertEqual(status, 200)
        self.assertIn(email, self.sent_codes)
        status, registered = self.api(opener, "/api/auth/register", "POST", {
            "registrationId": requested["registrationId"],
            "code": self.sent_codes[email],
        })
        self.assertEqual(status, 201)
        return registered

    @staticmethod
    def sample_state():
        return {
            "version": 1,
            "banks": [],
            "completed": [],
            "wrong": [],
            "favorites": [],
            "preferences": {
                "autoNextCorrect": True,
                "shuffleOptions": False,
                "mockShuffleQuestions": True,
            },
            "lastPractice": None,
        }

    def test_registration_requires_human_verification_and_matching_passwords(self):
        opener, _ = self.browser()
        status, result = self.api(opener, "/api/auth/registration-code", "POST", {
            "email": "student@example.com",
            "password": "safe-password-2026",
            "passwordConfirm": "different-password",
            "humanToken": "human-ok",
        })
        self.assertEqual(status, 400)
        self.assertIn("不一致", result["error"])

        status, result = self.api(opener, "/api/auth/registration-code", "POST", {
            "email": "student@example.com",
            "password": "safe-password-2026",
            "passwordConfirm": "safe-password-2026",
            "humanToken": "wrong",
        })
        self.assertEqual(status, 400)
        self.assertIn("人机验证", result["error"])

    def test_register_login_logout_and_csrf(self):
        first, first_jar = self.browser()
        registered = self.register(first)
        self.assertTrue(registered["authenticated"])
        session_cookie = next(cookie for cookie in first_jar if cookie.name == server.AUTH_SESSION_COOKIE_NAME)
        self.assertTrue(session_cookie.has_nonstandard_attr("HttpOnly"))

        status, session = self.api(first, "/api/auth/session")
        self.assertEqual(status, 200)
        self.assertTrue(session["authenticated"])
        self.assertEqual(session["user"]["email"], "student@example.com")

        status, _ = self.api(first, "/api/state", "PUT", {"state": self.sample_state()})
        self.assertEqual(status, 403)
        status, saved = self.api(
            first, "/api/state", "PUT", {"state": self.sample_state()}, csrf=session["csrfToken"]
        )
        self.assertEqual(status, 200)
        self.assertTrue(saved["saved"])

        status, _ = self.api(first, "/api/auth/logout", "POST", {}, csrf=session["csrfToken"])
        self.assertEqual(status, 200)
        status, state = self.api(first, "/api/state")
        self.assertEqual(status, 401)
        self.assertEqual(state["code"], "AUTH_REQUIRED")

        second, _ = self.browser()
        status, logged_in = self.api(second, "/api/auth/login", "POST", {
            "email": "student@example.com",
            "password": "safe-password-2026",
        })
        self.assertEqual(status, 200)
        status, restored = self.api(second, "/api/state")
        self.assertEqual(status, 200)
        self.assertTrue(restored["hasState"])
        self.assertTrue(restored["state"]["preferences"]["autoNextCorrect"])
        self.assertTrue(logged_in["csrfToken"])

    def test_first_account_migrates_existing_anonymous_state(self):
        opener, _ = self.browser()
        server.AUTH_REQUIRED = False
        self.api(opener, "/api/state")
        status, _ = self.api(opener, "/api/state", "PUT", {"state": self.sample_state()})
        self.assertEqual(status, 200)
        server.AUTH_REQUIRED = True

        registered = self.register(opener, "migration@example.com")
        status, restored = self.api(opener, "/api/state")
        self.assertEqual(status, 200)
        self.assertTrue(restored["hasState"])
        self.assertTrue(restored["state"]["preferences"]["autoNextCorrect"])
        self.assertTrue(registered["csrfToken"])

    def test_wrong_verification_code_does_not_create_account(self):
        opener, _ = self.browser()
        status, requested = self.api(opener, "/api/auth/registration-code", "POST", {
            "email": "wrong-code@example.com",
            "password": "safe-password-2026",
            "passwordConfirm": "safe-password-2026",
            "humanToken": "human-ok",
        })
        self.assertEqual(status, 200)
        status, result = self.api(opener, "/api/auth/register", "POST", {
            "registrationId": requested["registrationId"],
            "code": "000000" if self.sent_codes["wrong-code@example.com"] != "000000" else "999999",
        })
        self.assertEqual(status, 400)
        self.assertIn("验证码", result["error"])
        with server.database_session() as connection:
            count = connection.execute("SELECT COUNT(*) AS count FROM users").fetchone()["count"]
        self.assertEqual(count, 0)


if __name__ == "__main__":
    unittest.main()

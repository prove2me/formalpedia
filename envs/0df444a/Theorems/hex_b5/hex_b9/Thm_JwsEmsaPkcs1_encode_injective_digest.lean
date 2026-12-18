-- Prove2me | Theorems.hex_b5.hex_b9.Thm_JwsEmsaPkcs1_encode_injective_digest
-- name    : JwsEmsaPkcs1.encode_injective_digest
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:04:38.87153+00:00
-- url     : https://prove2.me/theorems/b5b9a8c9-6a11-5f90-a16f-0b0cc4c25299
-- title:
--   EMSA-PKCS1-v1_5 encoding is injective in the digest
-- statement:
--   **Distinct digests give distinct encodings.** Fix a prefix and an intended length. If two messages both encode successfully and their hash values differ, then their encoded messages differ. No assumption on the hash length is needed. This reflects that $T=\mathrm{prefix}\Vert\mathrm{Hash}(M)$ sits at a fixed position at the end of $\mathrm{EM}$ in RFC 8017 section 9.2 step 5.
-- source:
--   RFC 8017 (Moriarty, Kaliski, Jonsson, Rusch, Nov 2016), https://www.rfc-editor.org/rfc/rfc8017.html#section-9.2, sections 8.2.1, 8.2.2, 9.2

import Mathlib
import Definitions.hex_00.hex_9a.Def_JwsEmsaPkcs1

namespace JwsEmsaPkcs1

/-- RFC 8017 section 9.2: with a fixed prefix and `emLen`, distinct hash values give
distinct encoded messages. -/
theorem encode_injective_digest (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (M1 M2 : List UInt8) (emLen : ℕ) (EM1 EM2 : List UInt8)
    (h1 : encode Hash tooLong pfx M1 emLen = some EM1)
    (h2 : encode Hash tooLong pfx M2 emLen = some EM2) (hne : Hash M1 ≠ Hash M2) :
    EM1 ≠ EM2 := by sorry

end JwsEmsaPkcs1

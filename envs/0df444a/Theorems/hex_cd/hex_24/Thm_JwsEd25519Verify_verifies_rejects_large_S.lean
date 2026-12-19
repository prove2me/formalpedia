-- Prove2me | Theorems.hex_cd.hex_24.Thm_JwsEd25519Verify_verifies_rejects_large_S
-- name    : JwsEd25519Verify.verifies_rejects_large_S
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:20:57.026327+00:00
-- url     : https://prove2.me/theorems/cd243ca8-fdc6-5c6b-96e9-cc99bd1072cf
-- title:
--   Ed25519: verification rejects S at least L
-- statement:
--   For any $H$, $pk$, $M$, any 32-octet first half $R_b$ and any $S$ with $L\le S<2^{256}$, neither verification accepts $R_b\,\|\,$`encodeScalar S`: the scalar half fails to decode. So an honest signature cannot be turned into another accepted one by replacing $S$ with $S+L$ (when $S+L<2^{256}$), whatever $R_b$ and the hash.
-- source:
--   RFC 8032 section 5.1.7 (https://www.rfc-editor.org/rfc/rfc8032.html#section-5.1.7) step 1

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- A signature whose scalar half is at least L is rejected by both verification variants. -/
theorem verifies_rejects_large_S (H : List Byte → ℕ) (pk M Rb : List Byte)
    (hR : Rb.length = 32) (S : ℕ) (h1 : L ≤ S) (h2 : S < 2 ^ 256) :
    ¬ Verifies H pk M (Rb ++ encodeScalar S) ∧ ¬ VerifiesStrict H pk M (Rb ++ encodeScalar S) := by sorry

end JwsEd25519Verify

-- Prove2me | Theorems.hex_b0.hex_1c.Thm_JwsEd25519Enc_parseSig_sigBytes
-- name    : JwsEd25519Enc.parseSig_sigBytes
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:13:44.253908+00:00
-- url     : https://prove2.me/theorems/b01c47fa-44a6-54d1-988a-3acb4924c54a
-- title:
--   Ed25519 signature parsing inverts the layout
-- statement:
--   For all $x,y,S$ with $y<p$ and $S<L$: `parseSig (sigBytes x y S) = some ((y, x mod 2), S)`. Source: RFC 8032 §5.1.6 step 6 and §5.1.7 step 1.
-- source:
--   RFC 8032 section 5.1.6 step 6 and section 5.1.7 step 1

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

namespace JwsEd25519Enc

/-- Parsing inverts the signature layout for y < p and S < L. -/
theorem parseSig_sigBytes (x y S : ℕ) (hy : y < p) (hS : S < L) :
    parseSig (sigBytes x y S) = some ((y, x % 2), S) := by sorry

end JwsEd25519Enc

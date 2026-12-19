-- Prove2me | Theorems.hex_ab.hex_9c.Thm_JwsEd448Enc_parseSig_rejects_large_S
-- name    : JwsEd448Enc.parseSig_rejects_large_S
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:38:06.418815+00:00
-- url     : https://prove2.me/theorems/ab9cc257-439b-50fa-ba64-db57d59e310e
-- title:
--   Ed448 signature parsing rejects a scalar half at least L
-- statement:
--   For all $x,y,S$ with $y<p$ and $L\le S<2^{456}$, parsing the 114 octets of `sigBytes x y S` fails. So a valid signature cannot be changed to an accepted one by adding $L$ to the scalar half (when the sum is below $2^{456}$). Source: RFC 8032 §5.2.7 step 1.
-- source:
--   RFC 8032 section 5.2.7 step 1

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- A signature whose scalar half is at least L is rejected at parsing, whatever the point half. -/
theorem parseSig_rejects_large_S (x y S : ℕ) (hy : y < p) (h1 : L ≤ S) (h2 : S < 2 ^ 456) :
    parseSig (sigBytes x y S) = none := by sorry

end JwsEd448Enc

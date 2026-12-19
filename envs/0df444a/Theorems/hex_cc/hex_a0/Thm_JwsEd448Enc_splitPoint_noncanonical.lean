-- Prove2me | Theorems.hex_cc.hex_a0.Thm_JwsEd448Enc_splitPoint_noncanonical
-- name    : JwsEd448Enc.splitPoint_noncanonical
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:35:12.331403+00:00
-- url     : https://prove2.me/theorems/cca05951-173f-5605-8835-f4848894e26c
-- title:
--   Ed448 point decoding rejects y at least p
-- statement:
--   For every integer $n<2^{456}$ whose value with bit 455 cleared, $n \bmod 2^{455}$, is at least $p$, the 57-octet little-endian string of $n$ is rejected: `splitPoint` returns nothing. This covers both values of the sign bit and non-canonical $y$ in $[p,2^{455})$. Source: RFC 8032 §5.2.3 step 1 ("If the resulting value is >= p, decoding fails").
-- source:
--   RFC 8032 section 5.2.3 step 1

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- A 57-octet string whose y-part is at least p is rejected by decoding step 1. -/
theorem splitPoint_noncanonical (n : ℕ) (h1 : p ≤ n % 2 ^ 455) (h2 : n < 2 ^ 456) :
    splitPoint (leBytes 57 n) = none := by sorry

end JwsEd448Enc

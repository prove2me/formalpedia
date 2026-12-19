-- Prove2me | Theorems.hex_ac.hex_46.Thm_JwsEd448Enc_encodePoint_injective
-- name    : JwsEd448Enc.encodePoint_injective
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:24:08.054478+00:00
-- url     : https://prove2.me/theorems/ac467e57-8dc0-5dab-b1c7-a33b4aa23be3
-- title:
--   Ed448 point encoding determines y and the parity of x
-- statement:
--   For all $x,y,x',y'$ with $y<p$ and $y'<p$, if `encodePoint x y = encodePoint x' y'` then $y=y'$ and $x\bmod 2=x'\bmod 2$. Source: RFC 8032 §5.2.2.
-- source:
--   RFC 8032 section 5.2.2

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- Two encodings of points with y below p are equal only if the y-coordinates and the parities of x agree. -/
theorem encodePoint_injective (x y x' y' : ℕ) (hy : y < p) (hy' : y' < p)
    (e : encodePoint x y = encodePoint x' y') : y = y' ∧ x % 2 = x' % 2 := by sorry

end JwsEd448Enc

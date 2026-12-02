-- Prove2me | Theorems.hex_7f.hex_d1.Thm_CityGG_ddh
-- name    : CityGG.ddh
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:15:20.942902+00:00
-- url     : https://prove2.me/theorems/7fd15683-ecca-50d6-918a-0e244df220e0
-- title:
--   Generic lower bound for decisional Diffie–Hellman
-- statement:
--   For every $(m,e)$-bounded generic algorithm $T$ with Boolean output,
--   $$\Big|\Pr_{x,y}\big[T(1,x,y,xy)=1\big]-\Pr_{x,y,z}\big[T(1,x,y,z)=1\big]\Big|\le\frac{3\min\big(e,\binom{m+5}{2}\big)}{p}.$$
-- source:
--   V. Shoup, Lower Bounds for Discrete Logarithms and Related Problems, EUROCRYPT 1997, https://doi.org/10.1007/3-540-69053-0_18 (Theorems 1-3: generic DLOG, DH and DDH bounds); model of U. Maurer, Abstract Models of Computation in Cryptography, IMA C&C 2005, https://doi.org/10.1007/11586821_1 (Section 3). Constants are this formalization's.

import Definitions.hex_c5.hex_bc.Def_CityGG

namespace CityGG

/-- **Generic DDH bound.** A generic algorithm with at most `m` group operations and `e`
equality queries distinguishes DDH tuples from random tuples with advantage at most
`3 · min(e, C(m + 5, 2)) / p`. -/
theorem ddh (p : ℕ) [Fact p.Prime] (T : GAlg Bool) (m e : ℕ) (hT : T.Bounded m e) :
    ddhAdv p T ≤ 3 * (min e ((m + 5).choose 2) : ℕ) / (p : ℝ) := by sorry

end CityGG

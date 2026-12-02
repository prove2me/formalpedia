-- Prove2me | Theorems.hex_7a.hex_5a.Thm_CityGG_cdh
-- name    : CityGG.cdh
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:15:20.844636+00:00
-- url     : https://prove2.me/theorems/7a5a8445-0ae0-5515-8d7f-24d210fa290b
-- title:
--   Generic lower bound for computational Diffie–Hellman
-- statement:
--   For every $(m,e)$-bounded generic algorithm $T$ that outputs a register index,
--   $$\Pr_{x,y}\big[\text{the register output by }T\text{ on }(1,x,y)\text{ holds }xy\big]\le\frac{\min\big(e,\binom{m+4}{2}\big)+2}{p}.$$
-- source:
--   V. Shoup, Lower Bounds for Discrete Logarithms and Related Problems, EUROCRYPT 1997, https://doi.org/10.1007/3-540-69053-0_18 (Theorems 1-3: generic DLOG, DH and DDH bounds); model of U. Maurer, Abstract Models of Computation in Cryptography, IMA C&C 2005, https://doi.org/10.1007/11586821_1 (Section 3). Constants are this formalization's.

import Definitions.hex_c5.hex_bc.Def_CityGG

namespace CityGG

/-- **Generic CDH bound.** A generic algorithm with at most `m` group operations and `e`
equality queries solves CDH with probability at most `(min(e, C(m + 4, 2)) + 2) / p`. -/
theorem cdh (p : ℕ) [Fact p.Prime] (T : GAlg ℕ) (m e : ℕ) (hT : T.Bounded m e) :
    cdhSucc p T ≤ ((min e ((m + 4).choose 2) : ℕ) + 2 : ℝ) / p := by sorry

end CityGG

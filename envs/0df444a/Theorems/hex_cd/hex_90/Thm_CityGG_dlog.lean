-- Prove2me | Theorems.hex_cd.hex_90.Thm_CityGG_dlog
-- name    : CityGG.dlog
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:15:21.039715+00:00
-- url     : https://prove2.me/theorems/cd9091d8-5e69-58f9-9800-78191b33a6b9
-- title:
--   Generic lower bound for discrete logarithms
-- statement:
--   For every $(m,e)$-bounded generic algorithm $T$ with outputs in $\mathbb Z_p$,
--   $$\Pr_x\big[T(1,x)=x\big]\le\frac{\min\big(e,\binom{m+3}{2}\big)+1}{p}.$$
-- source:
--   V. Shoup, Lower Bounds for Discrete Logarithms and Related Problems, EUROCRYPT 1997, https://doi.org/10.1007/3-540-69053-0_18 (Theorems 1-3: generic DLOG, DH and DDH bounds); model of U. Maurer, Abstract Models of Computation in Cryptography, IMA C&C 2005, https://doi.org/10.1007/11586821_1 (Section 3). Constants are this formalization's.

import Definitions.hex_c5.hex_bc.Def_CityGG

namespace CityGG

/-- **Generic DLOG bound (Shoup, Maurer).** A generic algorithm with at most `m` group
operations and `e` equality queries computes discrete logarithms in a group of prime order `p`
with probability at most `(min(e, C(m + 3, 2)) + 1) / p`. -/
theorem dlog (p : ℕ) [Fact p.Prime] (T : GAlg (ZMod p)) (m e : ℕ) (hT : T.Bounded m e) :
    dlogSucc p T ≤ ((min e ((m + 3).choose 2) : ℕ) + 1 : ℝ) / p := by sorry

end CityGG

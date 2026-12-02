-- Prove2me | Theorems.hex_53.hex_83.Thm_CityGG_dlog_tight
-- name    : CityGG.dlog_tight
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:15:21.375503+00:00
-- url     : https://prove2.me/theorems/5383b591-a869-5990-b853-4db6cd48b275
-- title:
--   The equality-query term of the DLOG bound is tight
-- statement:
--   For every $e<p$ there is an $(e+1,e)$-bounded generic algorithm $T$ with outputs in $\mathbb Z_p$ such that
--   $$\Pr_x\big[T(1,x)=x\big]=\frac{e+1}{p}.$$
-- source:
--   V. Shoup, Lower Bounds for Discrete Logarithms and Related Problems, EUROCRYPT 1997, https://doi.org/10.1007/3-540-69053-0_18 (Theorems 1-3: generic DLOG, DH and DDH bounds); model of U. Maurer, Abstract Models of Computation in Cryptography, IMA C&C 2005, https://doi.org/10.1007/11586821_1 (Section 3). Constants are this formalization's.

import Definitions.hex_c5.hex_bc.Def_CityGG

namespace CityGG

/-- **The equality-query bound is tight.** For every `e < p` there is a generic algorithm
with `e + 1` group operations and `e` equality queries that computes discrete logarithms with
probability exactly `(e + 1) / p`. -/
theorem dlog_tight (p : ℕ) [Fact p.Prime] (e : ℕ) (he : e < p) :
    ∃ T : GAlg (ZMod p), T.Bounded (e + 1) e ∧ dlogSucc p T = ((e : ℝ) + 1) / p := by sorry

end CityGG

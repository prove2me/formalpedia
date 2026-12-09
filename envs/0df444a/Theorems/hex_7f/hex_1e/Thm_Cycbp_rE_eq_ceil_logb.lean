-- Prove2me | Theorems.hex_7f.hex_1e.Thm_Cycbp_rE_eq_ceil_logb
-- name    : Cycbp.rE_eq_ceil_logb
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:52:51.703664+00:00
-- url     : https://prove2.me/theorems/7f1e3548-ee67-51f4-ba4e-1ca14a0d1de7
-- title:
--   $r_E(n,k)$ equals $\lceil\log_{k-1}(2n+k^2-5k)\rceil$
-- statement:
--   Let $r_E(n,k)$ (`rE n k`) be the least $\rho\in\mathbb N$ with $2n+k^2-5k\le (k-1)^\rho$, the argument computed with natural-number (truncated) subtraction.
--
--   Let $k\ge 4$ and $n\ge 3$ be natural numbers. Then $r_E(n,k)$, viewed as an integer, equals the integer ceiling of the real base-$(k-1)$ logarithm:
--   $$
--   r_E(n,k)=\Bigl\lceil \log_{k-1}\bigl(2n+k^2-5k\bigr)\Bigr\rceil .
--   $$
--
--   This identifies the combinatorially defined exponent with the closed formula appearing in the even case of Theorem 1.2 of Fabian, Morris and Szabó, so that the even-case bounds stated with $r_E$ give the theorem in its logarithmic form.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

namespace Cycbp

theorem rE_eq_ceil_logb (k n : ℕ) (hk : 4 ≤ k) (hn : 3 ≤ n) :
    ((rE n k : ℕ) : ℤ) =
      ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉ := by sorry

end Cycbp

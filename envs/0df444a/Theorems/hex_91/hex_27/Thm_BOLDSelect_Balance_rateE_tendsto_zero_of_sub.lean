-- Prove2me | Theorems.hex_91.hex_27.Thm_BOLDSelect_Balance_rateE_tendsto_zero_of_sub
-- name    : BOLDSelect.Balance.rateE_tendsto_zero_of_sub
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:58:47.884026+00:00
-- url     : https://prove2.me/theorems/91276173-6b5d-5190-873d-aed09b4aaa35
-- title:
--   Rates vanish along the diagonal (Assumption 2)
-- statement:
--   Assume Assumption 2 of §4. In its second clause, for every $\varepsilon>0$ there is $\delta>0$ such that $I_y(u;\theta)<\varepsilon$ whenever $\theta\in H_y=[a_y,b_y]$ and $|u-\theta|<\delta$. Let $m\in(a_y,b_y)$, and let $(t^n)$ and $(u^n)$ be real sequences with
--
--   $$t^n\to m,\qquad u^n-t^n\to0 .$$
--
--   Then
--
--   $$I_y(u^n;t^n)\to0 \quad\text{in }[0,\infty].$$
--
--   In the consistency argument this is applied with $t^n=\theta^n_y$, the sample mean of an alternative sampled infinitely often, and with $u^n$ a solution of (10). It shows that the denominator, or numerator, of a balance term in (12) tends to zero.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4 p. 3373, Assumption 2; used in the proof of Theorem 1 (p. 3374)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem rateE_tendsto_zero_of_sub {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (a b : Fin M → ℝ)
    (hA2 : Assumption2 Fam a b) (y : Fin M) (m : ℝ) (hm : m ∈ Ioo (a y) (b y))
    (t u : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 m)) (hu : Tendsto (fun n => u n - t n) atTop (𝓝 0)) :
    Tendsto (fun n => rateE Fam y (u n) (t n)) atTop (𝓝 0) := by sorry

end BOLDSelect.Balance

-- Prove2me | Theorems.hex_ac.hex_94.Thm_BOLDSelect_Balance_argmaxSet_eventually_singleton
-- name    : BOLDSelect.Balance.argmaxSet_eventually_singleton
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:15:56.779233+00:00
-- url     : https://prove2.me/theorems/ac94035c-488a-5456-a7af-6f50d50b3723
-- title:
--   A strict maximiser of the limits is eventually the unique current best
-- statement:
--   Let $\theta^n=(\theta^n_x)_{x\le M}$ be a sequence of vectors with $\theta^n_x\to\ell_x$ for every $x$. Suppose $b$ is a strict maximiser of the limits, i.e. $\ell_y<\ell_b$ for all $y\neq b$. Then eventually
--
--   $$\operatorname{argmax}_x\theta^n_x=\{b\}.$$
--
--   Applied to the sample means under BOLD, this says that once every sample mean converges, the current best $x^{*,n}$ of Figure 1 is eventually the alternative with the largest limit. This is used in the proofs of Theorems 1–4.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 Figure 1 (Step 1), used in §4 p. 3374 (proofs of Theorems 1-4)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem argmaxSet_eventually_singleton {M : ℕ} (θ : ℕ → Fin M → ℝ) (ℓ : Fin M → ℝ)
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (ℓ x))) (b : Fin M)
    (hb : ∀ y, y ≠ b → ℓ y < ℓ b) :
    ∀ᶠ n in atTop, argmaxSet (θ n) = {b} := by sorry

end BOLDSelect.Balance

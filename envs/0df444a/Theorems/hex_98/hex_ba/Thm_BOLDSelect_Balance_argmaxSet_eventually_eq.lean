-- Prove2me | Theorems.hex_98.hex_ba.Thm_BOLDSelect_Balance_argmaxSet_eventually_eq
-- name    : BOLDSelect.Balance.argmaxSet_eventually_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:15:56.652144+00:00
-- url     : https://prove2.me/theorems/98ba7cca-7d55-54f5-89b5-ebda5daaf7fd
-- title:
--   Eventual leader set when the top limits are frozen
-- statement:
--   Let $\theta^n=(\theta^n_x)_{x\le M}$ be a sequence of vectors with $\theta^n_x\to\ell_x$ for every $x$. Let $A$ be a nonempty set of indices and $m\in\mathbb R$ such that:
--
--   1. for every $x\in A$, eventually $\theta^n_x=m$;
--   2. for every $x\notin A$, $\ell_x<m$.
--
--   Then eventually
--
--   $$\operatorname{argmax}_x\theta^n_x=A .$$
--
--   In the proof of Theorem 1 (§4) this identifies the current-best set of BOLD (Step 1 of Figure 1) when the largest limits belong to alternatives whose sample means are frozen at a common value.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 Figure 1 (Step 1, $\arg\max_x\theta^n_x$), used in the proof of Theorem 1, §4 p. 3374

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem argmaxSet_eventually_eq {M : ℕ} (θ : ℕ → Fin M → ℝ) (ℓ : Fin M → ℝ)
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (ℓ x))) (A : Finset (Fin M)) (m : ℝ)
    (hA : A.Nonempty) (hin : ∀ x ∈ A, ∀ᶠ n in atTop, θ n x = m) (hout : ∀ x ∉ A, ℓ x < m) :
    ∀ᶠ n in atTop, argmaxSet (θ n) = A := by sorry

end BOLDSelect.Balance

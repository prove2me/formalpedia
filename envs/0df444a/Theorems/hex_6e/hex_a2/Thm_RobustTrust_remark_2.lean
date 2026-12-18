-- Prove2me | Theorems.hex_6e.hex_a2.Thm_RobustTrust_remark_2
-- name    : RobustTrust.remark_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:08.808719+00:00
-- url     : https://prove2.me/theorems/6ea2f114-d72b-5753-a032-4a65f463320a
-- title:
--   Remark 2 — Bayes-optimal profiles are exactly the weakly Pareto optimal points of W
-- statement:
--   For an admissible decision problem and $w\in W$: $w$ is the payoff profile of a private strategy that is Bayes-optimal at some belief if and only if no $v\in W$ has $v(\omega)>w(\omega)$ for every state $\omega$.
--
--   Differences from the source:
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Remark 2, p. 44 (PDF 45)

import Mathlib
import Definitions.hex_fd.hex_1c.Def_RobustTrust_Model
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Remark 2 (arXiv:2602.09490v3, Remark 2, p. 44 (PDF 45)). A profile `w ∈ W` is induced by a
Bayes-optimal private strategy at some belief if and only if it is weakly Pareto optimal in `W`:
there is no `v ∈ W` with `v(ω) > w(ω)` for every `ω ∈ Ω`. -/
theorem remark_2 {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    (w : Ω → ℝ) (hw : w ∈ feasibleProfiles D) :
    (∃ (σ : PrivStrat D) (μ : Belief Ω), payoffProfile D σ = w ∧ IsBayesOptimal D μ σ) ↔
      ¬ ∃ v ∈ feasibleProfiles D, ∀ ω, w ω < v ω := by sorry

end RobustTrust

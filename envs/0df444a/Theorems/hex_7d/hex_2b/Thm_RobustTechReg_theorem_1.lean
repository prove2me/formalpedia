-- Prove2me | Theorems.hex_7d.hex_2b.Thm_RobustTechReg_theorem_1
-- name    : RobustTechReg.theorem_1
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:56.564085+00:00
-- url     : https://prove2.me/theorems/7d2b4666-64b0-5156-a955-775647bb4d03
-- title:
--   Theorem 1 (Robustness) — the adaptive sandbox $\varphi^*$ solves (L) and (D)
-- statement:
--   **Theorem 1 (Robustness).** The adaptive sandbox $\varphi^*$, induced by the largest solution $\bar\ell$ of the principal's direct experimentation problem $\sup_\ell E[V(\mu_\ell,\ell)]$ over $\mathcal G$-stopping levels, is learning-robust and dually-robust: it belongs to $\Phi$, solves (L) for every agent preference $U\in\mathcal U$, and solves (D).
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - generalization: ℓ̄ is assumed to be the unique solution of the direct experimentation problem (p. 16) → ℓ̄ is the largest solution; uniqueness is not assumed; reason: the proof (pp. 52–54) uses only optimality of ℓ̄; under uniqueness the largest solution is the unique one, so the source claim is the special case
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Theorem 1, p. 16

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Theorem 1 (Robustness)** (arXiv:2408.17398v2, Theorem 1, p. 16). The adaptive sandbox
`φ* = sandbox ℓ̄`, induced by the largest solution `ℓ̄` of the direct experimentation problem
`sup_ℓ E[V(µ_ℓ, ℓ)]` over `G`-stopping levels, is learning-robust (it solves (L) for every agent
preference `U ∈ 𝓤`) and dually-robust (it solves (D)). -/
theorem theorem_1 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) :
    (∀ u ∈ AgentPrefs M.v, SolvesL S u (sandbox ℓbar)) ∧ SolvesD S (sandbox ℓbar) := by sorry

end RobustTechReg

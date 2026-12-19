-- Prove2me | Theorems.hex_67.hex_fe.Thm_RobustTechReg_theorem_1_v2
-- name    : RobustTechReg.theorem_1_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:49:13.88007+00:00
-- url     : https://prove2.me/theorems/67fe32cf-dc8a-5967-a718-a3726cf38998
-- title:
--   Theorem 1 (Robustness) — the adaptive sandbox $\varphi^*$ solves (L) and (D)
-- statement:
--   **Theorem 1 (Robustness).** The adaptive sandbox $\varphi^*$, induced by the largest solution $\bar\ell$ of the principal's direct experimentation problem $\sup_\ell E[V(\mu_\ell,\ell)]$ over $\mathcal G$-stopping levels, is learning-robust and dually-robust: it belongs to $\Phi$, solves (L) for every agent preference $U\in\mathcal U$, and solves (D). Here $\Phi$ is the set of adaptive mechanisms (conditions (i)–(iii) of §2.4, progressively measurable) for which the agent's problem (O) has a largest solution $\ell^*(\varphi,\mathcal F,U)$ for every $(\mathcal F,U)\in\mathfrak F\times\mathcal U$, and (L), (D) and dominance are taken over this $\Phi$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - correction: Φ is the set of processes satisfying (i)–(iii) of §2.4, and ℓ*(φ,F,U) exists for every φ ∈ Φ (footnote 26, Online Appendix VI.1) → Φ is the set of progressively measurable processes satisfying (i)–(iii) for which the agent's problem (O) has a largest solution for every (F,U) (InPhi_v2); reason: the existence claim fails for some processes satisfying (i)–(iii), e.g. an infinite subsidy at a level that is not the last non-prohibited one, where every stopping level reaching it with positive probability is optimal; for mechanisms in the restricted class the largest solution is the one the paper refers to, and the convention used for the remaining mechanisms (payoff 0) no longer enters the statement
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - generalization: ℓ̄ is assumed to be the unique solution of the direct experimentation problem (p. 16) → ℓ̄ is the largest solution; uniqueness is not assumed; reason: the proof (pp. 52–54) uses only optimality of ℓ̄; under uniqueness the largest solution is the unique one, so the source claim is the special case
--
--   **Formalization Note.** This statement supersedes `RobustTechReg.theorem_1`, which was disproved because its class $\Phi$ contained mechanisms for which (O) has no largest solution (a tax of $-\infty$ at an interior level) and whose payoff was then $0$ by convention; such a mechanism could beat the sandbox in (L) and (D) whenever the sandbox guarantee is negative. The statement includes that $\varphi^*$ itself lies in the restricted class.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Theorem 1, p. 16

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Theorem 1 (Robustness)** (arXiv:2408.17398v2, Theorem 1, p. 16). The adaptive sandbox
`φ* = sandbox ℓ̄`, induced by the largest solution `ℓ̄` of the direct experimentation problem
`sup_ℓ E[V(µ_ℓ, ℓ)]` over `G`-stopping levels, is learning-robust (it solves (L) for every agent
preference `U ∈ 𝓤`) and dually-robust (it solves (D)).

**Formalization Note** `Φ` is the class `InPhi_v2`: mechanisms satisfying (i)–(iii) of §2.4 that
are progressively measurable and for which the agent's problem (O) has a largest solution for
every `(F, U)` (the property asserted in footnote 26 / Online Appendix VI.1). In particular the
statement includes that `φ*` itself has these properties. This supersedes
`RobustTechReg.theorem_1`, where `Φ` also contained mechanisms for which (O) has no largest
solution and whose payoff was then set to `0` by convention. -/
theorem theorem_1_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) :
    (∀ u ∈ AgentPrefs M.v, SolvesL_v2 S u (sandbox ℓbar)) ∧ SolvesD_v2 S (sandbox ℓbar) := by sorry

end RobustTechReg

-- Prove2me | Theorems.hex_6f.hex_94.Thm_RobustTechReg_proposition_7
-- name    : RobustTechReg.proposition_7
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:59.811487+00:00
-- url     : https://prove2.me/theorems/6f94ec89-1738-5855-87ed-e7d38300da2a
-- title:
--   Proposition 7 — the sandbox is robust against undominated stopping rules
-- statement:
--   **Proposition 7.** Suppose $U(\mu,\cdot)$ is quasiconcave for each $\mu$ and the principal does not learn. Then $\varphi^*$ with hard limit $\bar\ell$ solves $\sup_\varphi\inf_{\mathcal F,\ell\in\mathrm{USR}[U_\varphi,\mathcal F]}E[V(\mu_\ell,\ell)]$ (for each such $U$) and $\sup_\varphi\inf_{\mathcal F,U,\ell\in\mathrm{USR}[U_\varphi,\mathcal F]}E[V(\mu_\ell,\ell)]$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - reading: "U(µ,·) quasiconcave for each µ" in the dual problem → the infimum over U ∈ 𝓤 satisfying the hypothesis; reason: the hypothesis is on the agent's preference, which ranges over 𝓤 in the dual problem
--   - reading: quasiconcavity on L → U(µ,y) ≥ min(U(µ,x), U(µ,z)) for x ≤ y ≤ z in L; reason: the ordinal definition, meaningful for discrete and continuous L
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix, Proposition 7, p. 22

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_1c.hex_cd.Def_RobustTechReg_SolvesDAdv

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Proposition 7 (Robustness against undominated stopping rules)** (arXiv:2408.17398v2, Online
Appendix Proposition 7, p. OA-22). Suppose that `U(µ,·)` is quasiconcave for each `µ ∈ Δ(Θ)` and
that the principal does not learn. Then the sandbox `φ*` with hard limit `ℓ̄` is both learning- and
dually-robust under any undominated stopping rule: it solves
`sup_φ inf_{F, ℓ ∈ USR[U_φ,F]} E[V(µ_ℓ,ℓ)]` and `sup_φ inf_{F, U, ℓ ∈ USR[U_φ,F]} E[V(µ_ℓ,ℓ)]`.

**Formalization Note** In the dual problem the agent's preference ranges over the preferences of
`𝓤` that satisfy the quasiconcavity hypothesis. -/
theorem proposition_7 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (hS : NoPrincipalLearning S) (ℓbar : Ω → L.Lvl)
    (hℓbar : IsLBar S ℓbar) :
    (∀ u ∈ AgentPrefs M.v, (∀ μ ∈ Set.Icc (0 : ℝ) 1, IsQuasiconcaveOn L.carrier (u.ind μ)) →
      SolvesUSR S {u} (sandbox ℓbar)) ∧
    SolvesUSR S {u | u ∈ AgentPrefs M.v ∧ ∀ μ ∈ Set.Icc (0 : ℝ) 1, IsQuasiconcaveOn L.carrier (u.ind μ)}
      (sandbox ℓbar) := by sorry

end RobustTechReg

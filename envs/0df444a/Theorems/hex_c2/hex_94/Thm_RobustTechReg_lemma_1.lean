-- Prove2me | Theorems.hex_c2.hex_94.Thm_RobustTechReg_lemma_1
-- name    : RobustTechReg.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:20.381834+00:00
-- url     : https://prove2.me/theorems/c2940f18-f238-5bba-97bb-1db4653f0cf6
-- title:
--   Lemma 1 (Experimentation comparative static) — strong set order of optimal stopping levels
-- statement:
--   **Lemma 1 (Experimentation comparative static).** Fix any $(\mathcal F,U)\in\mathfrak F\times\mathcal U$ and $\mathcal F$-stopping levels $\ell_1\le\ell_2$. The set of $\mathcal F$-stopping levels solving $\sup_{\ell\in[\ell_1,\ell_2]}E[V(\mu_\ell,\ell)]$ is dominated by the set of those solving $\sup_{\ell\in[\ell_1,\ell_2]}E[U(\mu_\ell,\ell)]$ in the strong set order: if $a$ solves the $U$-problem and $b$ the $V$-problem, then $a\vee b$ solves the $U$-problem and $a\wedge b$ solves the $V$-problem.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Lemma 1, p. 17

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 1 (Experimentation comparative static)** (arXiv:2408.17398v2, Lemma 1, p. 17). Fix any
`(F, U) ∈ 𝓕 × 𝓤` and `F`-stopping levels `ℓ₁ ≤ ℓ₂`. The set of `F`-stopping levels that solve
`sup_{ℓ ∈ [ℓ₁,ℓ₂]} E[V(µ_ℓ, ℓ)]` is dominated by the set of `F`-stopping levels that solve
`sup_{ℓ ∈ [ℓ₁,ℓ₂]} E[U(µ_ℓ, ℓ)]` in the strong set order: for `a` solving the `U`-problem and `b`
solving the `V`-problem, `a ∨ b` solves the `U`-problem and `a ∧ b` solves the `V`-problem. -/
theorem lemma_1 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (F : Learning S) (u : StatePayoff)
    (hu : u ∈ AgentPrefs M.v) (ℓ₁ ℓ₂ : Ω → L.Lvl) (h₁ : IsStopLevel F.F ℓ₁)
    (h₂ : IsStopLevel F.F ℓ₂) (h₁₂ : ∀ᵐ ω ∂M.P, ℓ₁ ω ≤ ℓ₂ ω) (a b : Ω → L.Lvl)
    (ha : IsOptOn M F.F u ℓ₁ ℓ₂ a) (hb : IsOptOn M F.F M.v ℓ₁ ℓ₂ b) :
    IsOptOn M F.F u ℓ₁ ℓ₂ (fun ω => max (a ω) (b ω)) ∧
      IsOptOn M F.F M.v ℓ₁ ℓ₂ (fun ω => min (a ω) (b ω)) := by sorry

end RobustTechReg

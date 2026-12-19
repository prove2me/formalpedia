-- Prove2me | Theorems.hex_5d.hex_6e.Thm_RobustTechReg_corollary_2
-- name    : RobustTechReg.corollary_2
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:53.986645+00:00
-- url     : https://prove2.me/theorems/5d6eeb73-f1ce-5d1e-b832-bcaf8400873b
-- title:
--   Corollary 2 — the deviating continuation stops no later than $\bar\ell$ on $A^<_{\ell_0}$
-- statement:
--   **Corollary 2.** In the setting of Lemma 9, for every $(\mathcal F,U)\in\mathfrak F\times\mathcal U$, the agent's continuation stopping level $\ell_{\varphi'}$ from $\ell_0$ facing $\varphi'$ satisfies $\ell_{\varphi'}\le\bar\ell$ almost surely on $A^<_{\ell_0}$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - reading: "to ease exposition, we will assume ℓ̄ is the unique solution" (§3, p. 16) → hypothesis UniquePrincipalOpt S; reason: the standing assumption of §3, used in the proof of this result
--   - reading: φ′ conditionally dominates φ* upon stopping at ℓ₀ → the inequality part of conditional dominance, as in Lemma 9; reason: Corollary 2 follows from Lemma 9 in the same context
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Corollary 2, p. 70

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Corollary 2** (arXiv:2408.17398v2, Corollary 2, p. 70). In the setting of Lemma 9, for every
`(F, U) ∈ 𝓕 × 𝓤`, the agent's continuation stopping level `ℓ_{φ'}` from `ℓ₀` facing `φ'` satisfies
`ℓ_{φ'} ≤ ℓ̄` almost surely on `A^<_{ℓ₀} = A ∩ {ℓ₀ < ℓ̄}`. -/
theorem corollary_2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (ℓ₀ : Ω → L.Lvl) (hℓ₀ : IsStopLevel S.G ℓ₀)
    (φ' : L.Lvl → Ω → EReal) (hφ' : InPhi S φ')
    (hdom : CondWeakDom S (sandbox ℓbar) φ' ℓ₀ (stopEvent S (sandbox ℓbar) ℓ₀))
    (A : Set Ω) (hA : MeasurableSet[stopSigma S.G ℓ₀] A) (F : Learning S) (u : StatePayoff)
    (hu : u ∈ AgentPrefs M.v) :
    ∀ᵐ ω ∂M.P, (ω ∈ A ∧ ℓ₀ ω < ℓbar ω) → contLStar S F u φ' ℓ₀ ω ≤ ℓbar ω := by sorry

end RobustTechReg

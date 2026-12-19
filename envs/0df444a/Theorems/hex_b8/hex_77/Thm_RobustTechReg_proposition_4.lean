-- Prove2me | Theorems.hex_b8.hex_77.Thm_RobustTechReg_proposition_4
-- name    : RobustTechReg.proposition_4
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:09.415312+00:00
-- url     : https://prove2.me/theorems/b877e241-e97f-5d61-8fae-d2f72fffd85a
-- title:
--   Proposition 4 — randomization and elicitation have no value (corrected: $\ell^*(\varphi,\mu,U)$ read as $\ell^*(\varphi,\mathcal F,U)$)
-- statement:
--   **Proposition 4.** Randomization and elicitation have no value: for a known $U\in\mathcal U$, $\sup_{\hat\varphi\in\hat\Phi}\inf_{\mathcal F}E[V(\mu_{\ell^*},\ell^*(\hat\varphi,\mathcal F,U))]=\sup_{\varphi\in\Phi}\inf_{\mathcal F}E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))]=$ (L).
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - correction: the right-hand side prints ℓ*(φ, µ, U) → ℓ*(φ, F, U); reason: ℓ* is defined with a learning process as second argument (p. 13), the infimum is over F and the right-hand side is named (L); the literal µ argument is ill-typed
--   - generalization: an auxiliary space supporting an independent Brownian motion → any auxiliary filtered probability space (Ω', P', G') and any nonempty message space R; reason: the Brownian space is a special case; the argument (direct control bound and Step 2 of Theorem 1) does not use the Brownian structure
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix, Proposition 4, p. 16

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_9c.hex_77.Def_RobustTechReg_augWorstL

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Proposition 4** (arXiv:2408.17398v2, Online Appendix Proposition 4, p. OA-16; `µ` read as `F`).
Randomization and elicitation have no value: for a known `U ∈ 𝓤`,
`sup_{φ̂ ∈ Φ̂} inf_{F ∈ 𝓕} E[V(µ_{ℓ*}, ℓ*(φ̂,F,U))] = sup_{φ ∈ Φ} inf_{F ∈ 𝓕} E[V(µ_{ℓ*}, ℓ*(φ,F,U))] =: (L)`.

**Formalization Note** The right-hand side prints `ℓ*(φ, µ, U)`; `ℓ*` takes the learning process as
its second argument (p. 13) and the infimum is over `F`, so it is `ℓ*(φ, F, U)`, i.e. (L). The
auxiliary space `(Ω', P', G')` is any filtered probability space (the paper uses one supporting an
independent Brownian motion); `R` is the message space of reports. -/
theorem proposition_4 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    {Ω' : Type*} [MeasurableSpace Ω'] {R : Type*} [MeasurableSpace R] [Nonempty R] (S : Setting M L)
    (P' : Measure Ω') [IsProbabilityMeasure P'] (G' : Filtration L.Lvl ‹MeasurableSpace Ω'›)
    (u : StatePayoff) (hu : u ∈ AgentPrefs M.v) :
    (⨆ φ ∈ {φ : L.Lvl → (Ω × Ω') → (L.Lvl → R) → EReal | InAugPhi S P' G' φ}, augWorstL S P' u φ) =
      ⨆ φ ∈ {φ : L.Lvl → Ω → EReal | InPhi S φ}, worstL S u φ := by sorry

end RobustTechReg

-- Prove2me | Theorems.hex_8e.hex_81.Thm_RobustTechReg_corollary_3
-- name    : RobustTechReg.corollary_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:14.759481+00:00
-- url     : https://prove2.me/theorems/8e81e2cb-67b8-53b8-8261-05264420c5f9
-- title:
--   Corollary 3 (Generalizing Keller et al. 2019) — flow risk aversion shortens ($h>s$) or lengthens ($h<s$) experimentation
-- statement:
--   **Corollary 3.** In the exponential bandit model with payoffs (Bandit-1), (Bandit-0), let $u_2=f\circ u_1$ with $u_1,u_2$ increasing concave, $u_1(0)=u_2(0)=0$, $f$ increasing concave. Under any learning process: (i) if $h>s$, the more flow risk averse agent stops sooner; (ii) if $h<s$, she stops later.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - reading: "stops sooner/later" → the largest optimal stopping levels (no mechanism) are ordered a.s.; reason: the selection of ℓ* in the main text; Lemma 1's strong set order gives this order
--   - reading: the bandit model mapped into the framework (θ = 1 the good risky arm) → λ·u_k(h) > u_k(s) for both agents, r, λ, h, s > 0; reason: in the framework the payoff in the beneficial state increases with the level (standing assumption)
--   - reading: "increasing" utilities and f → strictly increasing; reason: as in Assumption 1
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix, Corollary 3, p. 8

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_25.hex_f2.Def_RobustTechReg_banditPayoff

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Corollary 3 (Generalizing Keller et al. (2019))** (arXiv:2408.17398v2, Online Appendix Corollary 3,
p. OA-8). In the exponential bandit model with payoffs (Bandit-1) and (Bandit-0), let the flow
utility `u₂ = f ∘ u₁` be more flow risk averse than `u₁` (`u₁, u₂` increasing concave with
`u₁(0) = u₂(0) = 0`, `f` increasing concave). Under any learning process:
(i) if `h > s`, the more flow risk averse agent stops sooner;
(ii) if `h < s`, the more flow risk averse agent stops later.

**Formalization Note** "Stops sooner/later" compares the agents' largest optimal stopping levels
(no mechanism), a.s. The risky arm is the beneficial technology state of the model, so
`λ·u_k(h) > u_k(s)` (the payoff `u(1,·)` is increasing, as the standing assumptions require). -/
theorem corollary_3 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (u₁ u₂ f : ℝ → ℝ) (hu₁ : StrictMono u₁)
    (hu₂ : StrictMono u₂) (hc₁ : ConcaveOn ℝ Set.univ u₁) (hc₂ : ConcaveOn ℝ Set.univ u₂)
    (h0₁ : u₁ 0 = 0) (h0₂ : u₂ 0 = 0) (hf : StrictMono f) (hfc : ConcaveOn ℝ Set.univ f)
    (hcomp : u₂ = f ∘ u₁) (lam r h s : ℝ) (hlam : 0 < lam) (hr : 0 < r) (hh : 0 < h) (hs : 0 < s)
    (hgood₁ : u₁ s < lam * u₁ h) (hgood₂ : u₂ s < lam * u₂ h) (F : Learning S)
    (ℓ₁ ℓ₂ : Ω → L.Lvl) (h₁ : IsLargestMax M F.F (banditPayoff u₁ lam r h s) ℓ₁)
    (h₂ : IsLargestMax M F.F (banditPayoff u₂ lam r h s) ℓ₂) :
    (s < h → ∀ᵐ ω ∂M.P, ℓ₂ ω ≤ ℓ₁ ω) ∧ (h < s → ∀ᵐ ω ∂M.P, ℓ₁ ω ≤ ℓ₂ ω) := by sorry

end RobustTechReg

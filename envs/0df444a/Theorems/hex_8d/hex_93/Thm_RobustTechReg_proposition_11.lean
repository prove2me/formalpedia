-- Prove2me | Theorems.hex_8d.hex_93.Thm_RobustTechReg_proposition_11
-- name    : RobustTechReg.proposition_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:26.704208+00:00
-- url     : https://prove2.me/theorems/8d9331a0-c5fe-55e8-ae26-115a972fb478
-- title:
--   Proposition 11 — the static nonlinear tax implements the first best belief by belief
-- statement:
--   **Proposition 11.** With no principal learning and a known $U\in\mathcal U$, for every static learning process $\mathcal F\in\mathfrak F_s$: $E[V(\mu_{\ell^*},\ell^*(\varphi^s,\mathcal F,U))]=\sup_\ell E[V(\mu_\ell,\ell)]$ over $\mathcal F$-stopping levels.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - reading: ℓ*(φ^s, G, F) → ℓ*(φ^s, F, U), the agent's largest optimal stopping level; reason: the notation lists the principal's and the agent's filtrations; U is the known preference
--   - encoding: (l*_V)^{−1} and d(l*_V)^{−1} → the generalized inverse µ*_V, extended by 0 below the technology domain and 1 above it, and its Lebesgue–Stieltjes measure on (0,l); reason: the constant extension defines a monotone function on ℝ without changing any technology-level instance; unlike the weak-optimism convention it does not force the inverse at the top level to equal 1
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix, Proposition 11, p. 29

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_12.hex_93.Def_RobustTechReg_staticTax

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Proposition 11** (arXiv:2408.17398v2, Online Appendix Proposition 11, p. OA-29). With no
principal learning and a known `U ∈ 𝓤`, the static nonlinear tax `φ^s` fully internalizes the
externality belief by belief: for every static learning process `F ∈ 𝓕_s`,
`E[V(µ_{ℓ*}, ℓ*(φ^s, F, U))] = sup_ℓ E[V(µ_ℓ, ℓ)]` over `F`-stopping levels `ℓ`.

**Formalization Note** The printed `ℓ*(φ^s, G, F)` is the agent's largest optimal stopping level
facing `φ^s` under the learning process `F` (with the principal's `G`). -/
theorem proposition_11 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (hS : NoPrincipalLearning S) (u : StatePayoff)
    (hu : u ∈ AgentPrefs M.v) (F : Learning S) (hF : IsStaticLearning S F) :
    ((outcome S F u (staticTax M.v u L) : ℝ) : EReal) =
      ⨆ ℓ : Ω → L.Lvl, ⨆ (_ : IsStopLevel F.F ℓ), ((payVal M F.F M.v ℓ : ℝ) : EReal) := by sorry

end RobustTechReg

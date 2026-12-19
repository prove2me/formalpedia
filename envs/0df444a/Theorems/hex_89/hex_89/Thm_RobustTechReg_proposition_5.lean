-- Prove2me | Theorems.hex_89.hex_89.Thm_RobustTechReg_proposition_5
-- name    : RobustTechReg.proposition_5
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:50.909616+00:00
-- url     : https://prove2.me/theorems/89891120-86f8-5fbb-b520-fd1ddc9b4aff
-- title:
--   Proposition 5 (Robust regulation with endogenous agent information) (corrected: sign of the flow information)
-- statement:
--   **Proposition 5 (Robust regulation with endogenous agent information).** On a continuous technology space, when the agent jointly chooses her learning process and stopping level and pays the information cost $\int_0^\ell C(I_s)\,ds$, the adaptive sandbox $\varphi^*$ solves $\sup_{\varphi\in\Phi}\inf_{(C,H)\in\mathcal E}E[V(\mu_{\ell^*},\ell^*(\varphi,(H,C),U))]$ for every known $U\in\mathcal U$, and $\sup_{\varphi\in\Phi}\inf_{(C,H)\in\mathcal E,\,U\in\mathcal U}E[V(\mu_{\ell^*},\ell^*(\varphi,(H,C),U))]$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - correction: flow information I_l = E[lim (H(E[θ|F_{l′}]) − H(E[θ|F_l ∨ G_{l′}]))/(l′−l) | F_l] → numerator H(E[θ|F_l ∨ G_{l′}]) − H(E[θ|F_{l′}]) (uncertainty reduction); reason: E[θ|F_l ∨ G_{l′}] = E[E[θ|F_{l′}] | F_l ∨ G_{l′}], so for concave H the printed numerator has nonpositive conditional mean and C(I) ≤ C(0) = 0, i.e. free or subsidized information; the proof (p. OA-18) uses "C ≥ 0"
--   - reading: the endogenous-information model (lim_{l′↓l}, ∫_0^ℓ … ds) on a general technology space → L = [a,b] with a < b; the integral runs from min L; reason: the flow information and the cost integral are defined only for a continuum of levels
--   - reading: the agent chooses any F ∈ 𝓕 and I_l is presumed well defined → F ranges over learning processes admitting a flow-information plan: right-continuous versions of E[θ|F_l] and E[θ|F_l ∨ G_{l′}], the limit existing a.s. and integrable, and a jointly measurable version of I; reason: the paper presumes I_l exists; versions make the pathwise limit and the cost integral well defined, and any two plans for the same F give the same expected cost
--   - reading: the information cost ∫_0^ℓ C(I_s) ds with I presumed well defined → the same integral ∫ C(I_s) ds ∈ [0, ∞] with a.s. nonnegativity of I recorded in each flow-information plan; reason: conditional Jensen gives I ≥ 0 and monotonicity with C(0)=0 gives C(I) ≥ 0, so no clipping changes the printed integrand
--   - reading: "ℓ*(φ,(H,C),U) the agent's optimal solution" → the largest stopping level among all solutions (F, ℓ) of the joint problem, the payoff taken at the worst learning process attaining it; 0 if no largest solution exists; reason: the largest-solution selection of §2.5; the paper does not say which of several optimal learning processes the agent uses
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix, Proposition 5, p. 18

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_f9.hex_c4.Def_RobustTechReg_endoWorst

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Proposition 5 (Robust regulation with endogenous agent information)** (arXiv:2408.17398v2,
Online Appendix Proposition 5, p. OA-18; corrected: sign of the flow information). On a continuous
technology space, when the agent chooses her learning process `F ∈ 𝓕` together with her stopping
level and pays the information cost `∫_0^ℓ C(I_s) ds`, the adaptive sandbox `φ*` solves
`sup_{φ ∈ Φ} inf_{(C,H) ∈ 𝓔} E[V(µ_{ℓ*}, ℓ*(φ,(H,C),U))]` for every known `U ∈ 𝓤`, and
`sup_{φ ∈ Φ} inf_{(C,H) ∈ 𝓔, U ∈ 𝓤} E[V(µ_{ℓ*}, ℓ*(φ,(H,C),U))]`.

**Formalization Note** The flow information is the uncertainty reduction
`H(E[θ|F_l ∨ G_{l'}]) − H(E[θ|F_{l'}])` per unit level (the printed order of the two terms makes
the cost nonpositive; see `FlowInfoPlan`). The construction (`lim_{l' ↓ l}`, `∫ … ds`) is the
continuous-time one of Online Appendix IV.2, so `L = [a, b]` with `a < b`. `ℓ̄` is the largest
solution of the direct experimentation problem and `φ* = sandbox ℓ̄`. -/
theorem proposition_5 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (hL : ∃ a b : ℝ, a < b ∧ L.carrier = Set.Icc a b)
    (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) :
    (∀ u ∈ AgentPrefs M.v, InPhi S (sandbox ℓbar) ∧
      ∀ φ, InPhi S φ → endoWorst S u φ ≤ endoWorst S u (sandbox ℓbar)) ∧
    (InPhi S (sandbox ℓbar) ∧ ∀ φ, InPhi S φ → endoWorstD S φ ≤ endoWorstD S (sandbox ℓbar)) := by sorry

end RobustTechReg

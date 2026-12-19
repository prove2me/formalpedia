-- Prove2me | Theorems.hex_53.hex_b9.Thm_RobustTechReg_theorem2_undominated_infinite_noinf_v2
-- name    : RobustTechReg.theorem2_undominated_infinite_noinf_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:17:07.107672+00:00
-- url     : https://prove2.me/theorems/53b9e0c1-d7f9-5657-a098-4862ec25d6db
-- title:
--   Sandbox undominated by mechanisms without infinite subsidies (infinite $\mathcal L$, $0<\mu_{0-}<1$)
-- statement:
--   Let the technology space $\mathcal L$ be infinite (a compact set of levels containing infinitely many points), and let the prior satisfy $0<\mu_{0-}<1$. Let $\bar\ell$ be the latest solution of the principal's optimal stopping problem under her own information $\mathcal G$, and assume that this optimal stopping level is unique. Let $\varphi^*$ be the adaptive sandbox: $\varphi^*_l=0$ for $l\le\bar\ell$ and $\varphi^*_l=+\infty$ for $l>\bar\ell$.
--
--   **Claim.** No mechanism $\varphi\in\Phi$ *without infinite subsidies* dominates $\varphi^*$. That is, there is no $\varphi\in\Phi$ such that $\varphi_\tau>-\infty$ almost surely for every $\mathcal G$-stopping level $\tau$, and
--
--   $$E\big[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))\big]\ \ge\ E\big[V(\mu_{\ell^*},\ell^*(\varphi^*,\mathcal F,U))\big]$$
--
--   for every learning process $\mathcal F$ and every agent preference $U$, with strict inequality for at least one pair $(\mathcal F,U)$.
--
--   Together with the companion statement for mechanisms that do grant an infinite subsidy with positive probability, this gives the first part of Theorem 2 (the adaptive sandbox is undominated) for an infinite technology space and an interior prior. The finite-space analogue is [theorem2_undominated_finite_all_v2](p2m:theorem/ea0138d4-c887-5d72-ad72-1c131a3cd00a).
--
--   **Formalization Note** $\Phi$ is `InPhi_v2`, the no-infinite-subsidy condition is `NoInfSubsidy`, and dominance is `Dominates`.
-- source:
--   Koh–Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Theorem 2 (p. 21), proof in Appendix A.5, pp. 63ff

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem2_undominated_infinite_noinf_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) :
    ¬ ∃ φ, InPhi_v2 S φ ∧ NoInfSubsidy S φ ∧ Dominates S φ (sandbox ℓbar) := by sorry
end RobustTechReg

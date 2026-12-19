-- Prove2me | Theorems.hex_b8.hex_8b.Thm_RobustTechReg_theorem2_undominated_infinite_interior_v2
-- name    : RobustTechReg.theorem2_undominated_infinite_interior_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:51:30.590494+00:00
-- url     : https://prove2.me/theorems/b88bc448-e9b1-5f63-bb5f-09a1725cd766
-- title:
--   Theorem 2 (i): the sandbox is undominated (infinite $\mathcal L$, interior prior)
-- statement:
--   This is the first part of Theorem 2 of the source (the adaptive sandbox is undominated) for an infinite technology space and an interior prior.
--
--   Let the technology space $\mathcal L$ be infinite, and let $0<\mu_{0-}<1$. Let $\bar\ell$ be the latest solution of the principal's optimal stopping problem, and assume the principal's optimal stopping level is unique. Then no mechanism $\varphi\in\Phi$ dominates the adaptive sandbox $\varphi^*$ ($\varphi^*_l=0$ for $l\le\bar\ell$, $+\infty$ above). That is, there is no $\varphi$ such that $E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))]\ge E[V(\mu_{\ell^*},\ell^*(\varphi^*,\mathcal F,U))]$ for every learning process $\mathcal F$ and preference $U$, with strict inequality for some.
--
--   The finite case is proved on the platform, both for mechanisms [without infinite subsidies](p2m:theorem/ea0138d4-c887-5d72-ad72-1c131a3cd00a) and for mechanisms [with them](p2m:theorem/ffb8cc43-e430-5353-880d-1bc7d445f07e).
--
--   **Formalization Note** $\Phi$ is `InPhi_v2`, and undominatedness is `Undominated_v2`.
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
theorem theorem2_undominated_infinite_interior_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω}
    {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hinf : ¬ L.carrier.Finite) (hp : 0 < M.prior ∧ M.prior < 1) :
    Undominated_v2 S (sandbox ℓbar) := by sorry
end RobustTechReg

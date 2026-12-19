-- Prove2me | Theorems.hex_cc.hex_fe.Thm_RobustTechReg_theorem3_cont_case_infsubsidy_interval_v2
-- name    : RobustTechReg.theorem3_cont_case_infsubsidy_interval_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:02:07.560094+00:00
-- url     : https://prove2.me/theorems/ccfe2e69-a41c-50e7-b377-7d98a89d8ee4
-- title:
--   Time-consistency, continuation case: deviations with an infinite subsidy (continuous $\mathcal L$)
-- statement:
--   Let the technology space $\mathcal L$ be infinite (hence, by the standing assumption, a nondegenerate closed interval) and $0<\mu_{0-}<1$. Let $\bar\ell$ be the principal's (largest, a.s. unique) optimal direct-experimentation stopping level, let $\varphi^*$ be the adaptive sandbox it induces ($\varphi^*_s=0$ for $s\le\bar\ell$, $\varphi^*_s=+\infty$ for $s>\bar\ell$), and let $h$ be a $G$-stopping level. Let $\varphi'\in\Phi$ be an adaptive mechanism whose continuation problems $\sup_{s\ge h}E[U(\mu_s,s)-\varphi'_s]$ all have largest solutions $\ell'=\ell'(F,U)$.
--
--   Assume that $\varphi'$ grants an infinite subsidy somewhere: there is a $G$-stopping level $s$ with
--
--   $$
--   P\bigl(\varphi'_s=-\infty\bigr)>0 .
--   $$
--
--   Then $\varphi'$ does not conditionally dominate $\varphi^*$ on the continuation event $\{\ell^*(\varphi^*,F,U)>h\}$.
--
--   Together with `theorem3_cont_case_interval_v2` and `theorem3_cont_case_top_interval_v2`, which treat deviations without infinite subsidies, this gives the continuation part of the time-consistency of the sandbox (Theorem 3).
--
--   This is the continuous-technology-space counterpart of the [finite case](p2m:theorem/20213647-b84b-5718-b952-ba68d5560ab0); together they cover every technology space.
-- source:
--   Koh--Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3, pp. 68-71), "phi* is time-consistent upon continuing", for deviations taking the value -infinity.

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_cont_case_infsubsidy_interval_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hLinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hinf : ¬ NoInfSubsidy S φ) :
    ¬ CondDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) := by sorry
end RobustTechReg

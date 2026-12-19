-- Prove2me | Theorems.hex_b5.hex_91.Thm_RobustTechReg_theorem3_stop_case_reach_interval_v2
-- name    : RobustTechReg.theorem3_stop_case_reach_interval_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:07:51.627778+00:00
-- url     : https://prove2.me/theorems/b591e391-d131-5d5d-aa11-96b575f75397
-- title:
--   Time-consistency, stopping case: deviations with an infinite subsidy reachable after $h$ (continuous $\mathcal L$)
-- statement:
--   Let the technology space $\mathcal L$ be infinite (hence, by the standing assumption, a nondegenerate closed interval) and $0<\mu_{0-}<1$. Let $\bar\ell$ be the principal's (largest, a.s. unique) optimal direct-experimentation stopping level, let $\varphi^*$ be the adaptive sandbox it induces ($\varphi^*_s=0$ for $s\le\bar\ell$, $\varphi^*_s=+\infty$ for $s>\bar\ell$), and let $h$ be a $G$-stopping level. Let $\varphi'\in\Phi$ be an adaptive mechanism whose continuation problems $\sup_{s\ge h}E[U(\mu_s,s)-\varphi'_s]$ all have largest solutions $\ell'=\ell'(F,U)$.
--
--   Assume that an infinite subsidy of $\varphi'$ can be **reached after $h$**: there is a $G$-stopping level $t$ with
--
--   $$
--   P\bigl(t\ge h,\ \varphi'_t=-\infty\bigr)>0 .
--   $$
--
--   Then $\varphi'$ does not conditionally dominate $\varphi^*$ on the stopping event $\{\ell^*(\varphi^*,F,U)=h\}$.
--
--   This is the remaining case of the stopping part of Theorem 3. When no infinite subsidy can be reached after $h$, the continuation problems from $h$ coincide with those of a mechanism without infinite subsidies (prohibit every level below $h$), and the conclusion follows from `theorem3_stop_case_interval_v2`.
--
--   This is the continuous-technology-space counterpart of the [finite case](p2m:theorem/ad0685cb-f160-5d79-9d5f-2463a521742a); together they cover every technology space.
-- source:
--   Koh--Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3, pp. 68-71), "phi* is time-consistent upon stopping", Case B, Lemma 9 and the remark following it on {phi'_{l0} = -infinity}, for deviations whose value -infinity is reached after h.

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_stop_case_reach_interval_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hLinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ)
    (hreach : ∃ t, IsStopLevel S.G t ∧ M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) := by sorry
end RobustTechReg

-- Prove2me | Theorems.hex_c6.hex_cd.Thm_RobustTechReg_theorem3_stop_case_interval_v2
-- name    : RobustTechReg.theorem3_stop_case_interval_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:02:06.424301+00:00
-- url     : https://prove2.me/theorems/c6cd8d3c-87f3-549b-a6ba-03baeec3c6e2
-- title:
--   Theorem 3 (stopping part): no deviation without infinite subsidies conditionally dominates the adaptive sandbox upon stopping (continuous $\mathcal L$)
-- statement:
--   This is the first part of Theorem 3, "the adaptive sandbox is time-consistent upon stopping", for a continuous technology space and for deviations without infinite subsidies.
--
--   Let the technology space $\mathcal L$ be infinite (hence, by the standing assumption, a nondegenerate closed interval) and $0<\mu_{0-}<1$. Assume the principal's optimal stopping problem over $\mathcal G$-stopping levels has an a.s. unique solution, whose largest version is $\bar\ell$, and let $\varphi^*=\varphi^*(\bar\ell)$ be the adaptive sandbox. Let $h$ be a $\mathcal G$-stopping level and let $\varphi'$ be an adaptive mechanism such that
--
--   1. $\varphi'\in\Phi$;
--   2. its continuation problems are well posed;
--   3. it gives no infinite subsidy: $\varphi'_s>-\infty$ a.s. for every $\mathcal G$-stopping level $s$.
--
--   Then $\varphi'$ does not conditionally dominate $\varphi^*$ on the stopping event $\{\ell^*(\varphi^*)=h\}$. That is, it is not the case that for every learning process $F$, every agent preference $U$ and every $A\in\mathcal G_h$,
--
--   $$
--   E\big[V(\mu_{\ell^*},\ell^*)\,1_{A\cap\{\ell^*=h\}}\big]\le E\big[V(\mu_{\ell'},\ell')\,1_{A\cap\{\ell^*=h\}}\big],
--   $$
--
--   with strict inequality for some $(F,U,A)$. Here $\ell^*=\ell^*(\varphi^*,F,U)$ and $\ell'$ is the agent's largest continuation solution from $h$ facing $\varphi'$.
--
--   In fact, weak conditional dominance forces $\ell'=h$ a.s. on $\{\ell^*=h\}$ for every $(F,U)$, so the two mechanisms give the principal identical payoffs on the stopping event.
--
--   **Formalization Note** `CondDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)` is conditional dominance on the stopping event. The hypothesis `NoInfSubsidy` restricts the deviations to mechanisms without $-\infty$ transfers at $\mathcal G$-stopping levels.
--
--   This is the continuous-technology-space counterpart of the [finite case](p2m:theorem/37ffb6bf-098e-58eb-b6bb-dfc8ce6cb03e); together they cover every technology space.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3, 'φ* is time-consistent upon stopping', Cases A and B, pp. 68-70) and Online Appendix I.3 (Lemma 9)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_stop_case_interval_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hLinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ) :
    ¬ CondDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) := by sorry
end RobustTechReg

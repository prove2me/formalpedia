-- Prove2me | Theorems.hex_c9.hex_79.Thm_RobustTechReg_theorem3_cont_case_interval_v2
-- name    : RobustTechReg.theorem3_cont_case_interval_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:02:07.092091+00:00
-- url     : https://prove2.me/theorems/c9794ad2-17bf-5323-a584-c86c50132bed
-- title:
--   Theorem 3: the adaptive sandbox is time-consistent upon continuing (finite $L$, no infinite subsidies) (continuous $\mathcal L$)
-- statement:
--   This is the "time-consistent upon continuing" half of Theorem 3 of the source, for continuous technology spaces and for deviations that give no infinite subsidy.
--
--   Let the technology space $\mathcal L$ be infinite (hence, by the standing assumption, a nondegenerate closed interval) and $0<\mu_{0-}<1$. Assume the principal's optimal stopping problem over $\mathcal G$-stopping levels has an a.s. unique solution, whose largest version is $\bar\ell$, and let $\varphi^*=\varphi^*(\bar\ell)$ be the adaptive sandbox. Let $h$ be a $\mathcal G$-stopping level such that $\bar\ell$ lies strictly below the top level $\max L$ with positive probability on $\{h<\bar\ell\}$.
--
--   Then no adaptive mechanism $\varphi'$ such that
--
--   1. $\varphi'\in\Phi$;
--   2. its continuation problems are well posed;
--   3. it gives no infinite subsidy ($\varphi'_s>-\infty$ a.s. for every $\mathcal G$-stopping level $s$)
--
--   conditionally dominates $\varphi^*$ at $h$ on the continuation event $\{\ell^*(\varphi^*,F,U)>h\}$. That is, it cannot be that for every $(F,U)\in\mathcal F\times\mathcal U$ and every $A\in\mathcal G_h$
--
--   $$
--   E\big[V(\mu_{\ell^*},\ell^*)\,1_{A\cap\{\ell^*>h\}}\big]\le E\big[V(\mu_{\ell'},\ell')\,1_{A\cap\{\ell^*>h\}}\big],
--   $$
--
--   with strict inequality for some $(F,U)$ and some $A$. Here $\ell^*=\ell^*(\varphi^*,F,U)$ is the agent's response to the sandbox, and $\ell'$ is the largest solution of her continuation problem from $h$ under $\varphi'$.
--
--   This is the continuation half of the sufficiency direction of Theorem 3. The stopping half is a separate statement.
--
--   **Formalization Note** The positivity condition on $\{h<\bar\ell,\ \bar\ell<\max L\}$ is `hnt`. It makes the uninformed agent's continuation objective finite.
--
--   This is the continuous-technology-space counterpart of the [finite case](p2m:theorem/d3017297-fc27-5d55-81e9-38027b7f5d5d); together they cover every technology space.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Theorem 3 (p. 25) and Appendix A.6, 'phi* is time-consistent upon continuing' (pp. 70-71)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_cont_case_interval_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hLinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ)
    (hnt : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} ≠ 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) := by sorry
end RobustTechReg

-- Prove2me | Theorems.hex_6f.hex_76.Thm_RobustTechReg_theorem3_cont_case_top_interval_v2
-- name    : RobustTechReg.theorem3_cont_case_top_interval_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:02:06.988483+00:00
-- url     : https://prove2.me/theorems/6f76734f-777f-5901-886c-05d350df957a
-- title:
--   Time-consistency, continuation case when $\bar\ell=L$ on $\{h<\bar\ell\}$ (continuous $\mathcal L$)
-- statement:
--   Let the technology space $\mathcal L$ be infinite (hence, by the standing assumption, a nondegenerate closed interval) and $0<\mu_{0-}<1$. Let $\bar\ell$ be the principal's (largest, a.s. unique) optimal direct-experimentation stopping level, let $\varphi^*$ be the adaptive sandbox it induces ($\varphi^*_s=0$ for $s\le\bar\ell$, $\varphi^*_s=+\infty$ for $s>\bar\ell$), and let $h$ be a $G$-stopping level. Let $\varphi'\in\Phi$ be an adaptive mechanism whose continuation problems $\sup_{s\ge h}E[U(\mu_s,s)-\varphi'_s]$ all have largest solutions $\ell'=\ell'(F,U)$.
--
--   Assume that $\varphi'$ grants no infinite subsidies ($\varphi'_s>-\infty$ a.s. for every $G$-stopping level $s$), and that on the event where the agent may continue the sandbox limit is the top level:
--
--   $$
--   P\bigl(h<\bar\ell,\ \bar\ell<L\bigr)=0 .
--   $$
--
--   Then $\varphi'$ does not conditionally dominate $\varphi^*$ on the continuation event $\{\ell^*(\varphi^*,F,U)>h\}$.
--
--   This is the remaining case of the continuation part of the time-consistency of the sandbox (Theorem 3). The case $P(h<\bar\ell<L)>0$ is `theorem3_cont_case_v2`. Here the sandbox imposes no binding limit on $\{h<\bar\ell\}$.
--
--   **Formalization Note** Conditional dominance is `CondDom` (weak dominance for every $(F,U)$ and every $\mathcal G_h$-event, strict for some), and $\ell'$ is `contLStar`.
--
--   This is the continuous-technology-space counterpart of the [finite case](p2m:theorem/89e86798-6543-539d-b6a4-d1133a7ff917); together they cover every technology space.
-- source:
--   Koh--Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3, pp. 68-71), "phi* is time-consistent upon continuing", degenerate case where the sandbox limit equals L on {h < ell-bar}.

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_cont_case_top_interval_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hLinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ)
    (htop : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} = 0) :
    ¬ CondDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) := by sorry
end RobustTechReg

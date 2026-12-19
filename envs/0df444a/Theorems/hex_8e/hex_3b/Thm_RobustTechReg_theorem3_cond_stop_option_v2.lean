-- Prove2me | Theorems.hex_8e.hex_3b.Thm_RobustTechReg_theorem3_cond_stop_option_v2
-- name    : RobustTechReg.theorem3_cond_stop_option_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:54:56.407592+00:00
-- url     : https://prove2.me/theorems/8e3b6abc-6835-58f8-8382-ab20e700dbc3
-- title:
--   Time-consistency upon stopping: a dominating deviation makes stopping at $h$ the cheapest option on $[h,\bar\ell]$
-- statement:
--   This is a step of Case B in the proof that the adaptive sandbox is time-consistent upon stopping (Theorem 3).
--
--   Let $L$ be finite and $0<\mu_{0-}<1$. Assume the principal's optimal stopping problem over $\mathcal G$-stopping levels has an a.s. unique solution, whose largest version is $\bar\ell$, and let $\varphi^*=\varphi^*(\bar\ell)$ be the adaptive sandbox. Let $h$ be a $\mathcal G$-stopping level and let $\varphi'$ be an adaptive mechanism such that
--
--   1. $\varphi'\in\Phi$;
--   2. its continuation problems are well posed;
--   3. it gives no infinite subsidy: $\varphi'_s>-\infty$ a.s. for every $\mathcal G$-stopping level $s$.
--
--   If $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the stopping event $\{\ell^*(\varphi^*)=h\}$, then almost surely on $\{h<\bar\ell\}$,
--
--   $$
--   \varphi'_h\le\varphi'_l\qquad\text{for every level } l\in L \text{ with } h\le l\le\bar\ell .
--   $$
--
--   So below the sandbox limit, the deviation never subsidises continuing beyond $h$: stopping at $h$ is the cheapest option up to $\bar\ell$. Together with Lemma 9 (the hard limit $\varphi'_s=+\infty$ beyond $\bar\ell$), this forces the agent facing $\varphi'$ to stop at $h$ whenever the sandbox agent does.
--
--   **Formalization Note** Weak conditional dominance is `CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)`. Transfers are extended reals; the statement is pathwise in $l$.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3, Case B, pp. 69-70) and Online Appendix I.3 (construction of the signal S and filtration F at level ℓ0, pp. 4-5)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_cond_stop_option_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ∀ l : L.Lvl, h ω ≤ l → l ≤ ℓbar ω → φ (h ω) ω ≤ φ l ω := by sorry
end RobustTechReg

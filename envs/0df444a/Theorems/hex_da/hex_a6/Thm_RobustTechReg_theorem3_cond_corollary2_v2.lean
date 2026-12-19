-- Prove2me | Theorems.hex_da.hex_a6.Thm_RobustTechReg_theorem3_cond_corollary2_v2
-- name    : RobustTechReg.theorem3_cond_corollary2_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:17:03.893887+00:00
-- url     : https://prove2.me/theorems/daa63347-9b90-54a5-bf4a-aacb9eac3d66
-- title:
--   Time-consistency: under a conditionally dominating deviation the agent never exceeds $\bar\ell$ (Corollary 2)
-- statement:
--   This is the conditional analogue of Corollary 1 (Corollary 2 of the source): a deviation that conditionally dominates the adaptive sandbox never lets the agent develop beyond the direct-experimentation level after $h$, whatever she learns and whatever her preference.
--
--   Let $L$ be finite and $0<\mu_{0-}<1$. Assume the principal's optimal stopping problem over $\mathcal G$-stopping levels has an a.s. unique solution, whose largest version is $\bar\ell$, and let $\varphi^*=\varphi^*(\bar\ell)$ be the adaptive sandbox. Let $h$ be a $\mathcal G$-stopping level and let $\varphi'$ be an adaptive mechanism such that
--
--   1. $\varphi'\in\Phi$;
--   2. its continuation problems are well posed;
--   3. it gives no infinite subsidy: $\varphi'_s>-\infty$ a.s. for every $\mathcal G$-stopping level $s$.
--
--   For a learning process $F$ and a preference $U\in\mathcal U$, write $\ell'(F,U)$ for the largest solution of the agent's continuation problem $\sup_{s\ge h}E[U(\mu_s,s)-\varphi'_s]$ over $F$-stopping levels $s\ge h$.
--
--   **Continuation case.** If $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the continuation event $\{\ell^*(\varphi^*)>h\}$, then for every $(F,U)\in\mathcal F\times\mathcal U$,
--   $$
--   \ell'(F,U)\le\bar\ell\quad\text{a.s. on }\{h<\bar\ell\}.
--   $$
--
--   **Stopping case.** If $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the stopping event $\{\ell^*(\varphi^*)=h\}$, then for every $(F,U)\in\mathcal F\times\mathcal U$,
--   $$
--   \ell'(F,U)=\bar\ell\quad\text{a.s. on }\{h=\bar\ell\}.
--   $$
--
--   This bound is used in both cases of the proof of time-consistency. It lets one compare the principal's payoffs under $\varphi'$ and $\varphi^*$ between $h$ and $\bar\ell$ only.
--
--   **Formalization Note** The agent's response to $\varphi'$ is `contLStar S F u φ h`.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3), Corollary 2 (p. 70) and Case A (pp. 68-69); unconditional analogue: Corollary 1 (p. 58)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_cond_corollary2_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ) :
    (CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) →
      ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
        ∀ᵐ ω ∂M.P, h ω < ℓbar ω → contLStar S F u φ h ω ≤ ℓbar ω) ∧
    (CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) →
      ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v,
        ∀ᵐ ω ∂M.P, h ω = ℓbar ω → contLStar S F u φ h ω = ℓbar ω) := by sorry
end RobustTechReg

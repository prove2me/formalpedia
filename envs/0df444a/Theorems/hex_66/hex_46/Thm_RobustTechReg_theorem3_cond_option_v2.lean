-- Prove2me | Theorems.hex_66.hex_46.Thm_RobustTechReg_theorem3_cond_option_v2
-- name    : RobustTechReg.theorem3_cond_option_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:36:56.145714+00:00
-- url     : https://prove2.me/theorems/664615d1-8c1e-5590-a181-fc87dc1a3c47
-- title:
--   Time-consistency, continuation case: a conditionally dominating deviation has the option property on $[h,\bar\ell]$
-- statement:
--   This is the conditional analogue of Lemma 5 (necessity of option), at a continuation node. It is a step in the proof that the adaptive sandbox is time-consistent upon continuing (Theorem 3).
--
--   Let $L$ be finite and $0<\mu_{0-}<1$. Assume the principal's optimal stopping problem over $\mathcal G$-stopping levels has an a.s. unique solution, whose largest version is $\bar\ell$, and let $\varphi^*=\varphi^*(\bar\ell)$ be the adaptive sandbox. Let $h$ be a $\mathcal G$-stopping level and let $\varphi'$ be an adaptive mechanism such that
--
--   1. $\varphi'\in\Phi$;
--   2. its continuation problems are well posed;
--   3. it gives no infinite subsidy: $\varphi'_s>-\infty$ a.s. for every $\mathcal G$-stopping level $s$;
--   4. $\bar\ell$ lies strictly below the top level $\max L$ with positive probability on $\{h<\bar\ell\}$.
--
--   If $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the continuation event $\{\ell^*(\varphi^*)>h\}$, then almost surely on $\{h<\bar\ell\}$,
--
--   $$
--   \varphi'_{\bar\ell}\le\varphi'_l\qquad\text{for every level } l\in L \text{ with } h\le l\le\bar\ell .
--   $$
--
--   So, after $h$, the transfer at the sandbox limit $\bar\ell$ is no larger than the transfer at any earlier level: the agent is never subsidised for going from $l$ to $\bar\ell$. Together with the conditional hard limit ($\varphi'_s=+\infty$ beyond $\bar\ell$), this is the "option" half of the statement that $\varphi'$ coincides with the sandbox after $h$ on the continuation event.
--
--   **Formalization Note** Weak conditional dominance is `CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)`. Hypothesis 4 is `hnt`. It plays the role of the assumption $\neg(\bar\ell=\max L\text{ a.s.})$ in the unconditional Lemma 5, and it makes the uninformed agent's continuation objective finite.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3, 'time-consistent upon continuing', pp. 70-71), applying Lemma 5 (Necessity of option, p. 58) after level ℓ0

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_cond_option_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ)
    (hnt : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} ≠ 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ∀ l : L.Lvl, h ω ≤ l → l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω := by sorry
end RobustTechReg

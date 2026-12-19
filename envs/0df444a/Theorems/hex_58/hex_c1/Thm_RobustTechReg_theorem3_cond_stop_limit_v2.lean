-- Prove2me | Theorems.hex_58.hex_c1.Thm_RobustTechReg_theorem3_cond_stop_limit_v2
-- name    : RobustTechReg.theorem3_cond_stop_limit_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:20:44.754851+00:00
-- url     : https://prove2.me/theorems/58c1e15b-71a2-5e0f-99eb-6f5591095200
-- title:
--   Lemma 9: below the sandbox limit, a deviation that dominates upon stopping has a hard limit at $\bar\ell$
-- statement:
--   This is Lemma 9 of the paper, the hard-limit step in the proof that the adaptive sandbox is time-consistent upon stopping (Theorem 3, Case B).
--
--   Let $L$ be finite and $0<\mu_{0-}<1$. Assume the principal's optimal stopping problem over $\mathcal G$-stopping levels has an a.s. unique solution, whose largest version is $\bar\ell$, and let $\varphi^*=\varphi^*(\bar\ell)$ be the adaptive sandbox. Let $h$ be a $\mathcal G$-stopping level and let $\varphi'$ be an adaptive mechanism such that
--
--   1. $\varphi'\in\Phi$;
--   2. its continuation problems are well posed;
--   3. it gives no infinite subsidy: $\varphi'_s>-\infty$ a.s. for every $\mathcal G$-stopping level $s$.
--
--   If $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the stopping event $\{\ell^*(\varphi^*)=h\}$, then for every $\mathcal G$-stopping level $s$,
--
--   $$
--   \varphi'_s=+\infty\qquad\text{almost surely on } \{h<\bar\ell<s\}.
--   $$
--
--   In words: on the histories where the sandbox limit has not yet been reached, a deviation that is weakly better for the principal whenever the sandbox agent stops at $h$ must forbid every level beyond $\bar\ell$. Together with the conditional hard limit on $\{h=\bar\ell\}$, it gives the hard limit of $\varphi'$ at $\bar\ell$ on the whole stopping case, from which Corollary 2 ($\ell^{\varphi'}\le\bar\ell$) follows.
--
--   **Formalization Note** Weak conditional dominance is `CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h)`: for every learning process and agent preference, $E[V(\mu_{\ell^*},\ell^*)\,1_{A\cap\{\ell^*=h\}}]\le E[V(\mu_{\ell'},\ell')\,1_{A\cap\{\ell^*=h\}}]$ for all $A\in\mathcal G_h$, where $\ell'$ is the agent's largest continuation solution from $h$ facing $\varphi'$. The paper states the lemma on $\{\varphi'_{\ell_0}>-\infty\}$; under the no-infinite-subsidy hypothesis that event has full probability.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3, Case B, Lemma 9, p. 69) and Online Appendix I.3 (Proof of Lemma 9, pp. 4-6)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_cond_stop_limit_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h))
    (s : Ω → L.Lvl) (hs : IsStopLevel S.G s) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → ℓbar ω < s ω → φ (s ω) ω = ⊤ := by sorry
end RobustTechReg

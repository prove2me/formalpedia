-- Prove2me | Theorems.hex_91.hex_b2.Thm_RobustTechReg_theorem3_cond_flat_v2
-- name    : RobustTechReg.theorem3_cond_flat_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:44:23.674193+00:00
-- url     : https://prove2.me/theorems/91b2be24-4599-54cf-a3c8-29cf08bcf716
-- title:
--   Time-consistency, continuation case: a conditionally dominating deviation is flat on $(h,\bar\ell]$
-- statement:
--   This result is a step in the proof that the adaptive sandbox is time-consistent upon continuing (Theorem 3). It shows that a deviation which conditionally dominates the sandbox after a continuation node must, like the sandbox, charge one and the same transfer at every level strictly between the node and the sandbox limit.
--
--   Let $L$ be finite and $0<\mu_{0-}<1$. Assume the principal's optimal stopping problem over $\mathcal G$-stopping levels has an a.s. unique solution, whose largest version is $\bar\ell$, and let $\varphi^*=\varphi^*(\bar\ell)$ be the adaptive sandbox. Let $h$ be a $\mathcal G$-stopping level and let $\varphi'$ be an adaptive mechanism such that
--
--   1. $\varphi'\in\Phi$;
--   2. its continuation problems are well posed;
--   3. it gives no infinite subsidy: $\varphi'_s>-\infty$ a.s. for every $\mathcal G$-stopping level $s$;
--   4. $\bar\ell$ lies strictly below the top level $\max L$ with positive probability on $\{h<\bar\ell\}$.
--
--   If $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the continuation event $\{\ell^*(\varphi^*)>h\}$, then almost surely on $\{h<\bar\ell\}$:
--
--   $$
--   \varphi'_{\bar\ell}\le\varphi'_h
--   \qquad\text{and}\qquad
--   \varphi'_l=\varphi'_{\bar\ell}\quad\text{for every level } l\in L \text{ with } h<l\le\bar\ell .
--   $$
--
--   Together with the conditional hard limit ($\varphi'_s=+\infty$ beyond $\bar\ell$), this says that after $h$ on the continuation event, $\varphi'$ has the shape of an adaptive sandbox with limit $\bar\ell$. The one possible difference is a weakly higher transfer for stopping immediately at $h$. The source's argument for time-consistency upon continuing ("$\varphi'$ must coincide with $\varphi^*$ when $\ell\ge\ell_0$ on $\{\ell^*>\ell_0\}$") rests on this shape.
--
--   **Formalization Note** Weak conditional dominance is `CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)`. Hypothesis 4 is `hnt`, as in `RobustTechReg.theorem3_cond_option_v2`.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3, 'time-consistent upon continuing', pp. 70-71): phi' must coincide with phi* after l0 on {l* > l0}; cf. Lemma 5 (p. 58) and the converse part of Theorem 3 (phi constant up to the limit, p. 71)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_cond_flat_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ) (hninf : NoInfSubsidy S φ)
    (hnt : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} ≠ 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → φ (ℓbar ω) ω ≤ φ (h ω) ω ∧
      ∀ l : L.Lvl, h ω < l → l ≤ ℓbar ω → φ l ω = φ (ℓbar ω) ω := by sorry
end RobustTechReg

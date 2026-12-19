-- Prove2me | Theorems.hex_5f.hex_1a.Thm_RobustTechReg_lemma8_conditional_weak_v2
-- name    : RobustTechReg.lemma8_conditional_weak_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:27:39.030252+00:00
-- url     : https://prove2.me/theorems/5f1acbee-8217-55d8-970a-aacc441e56eb
-- title:
--   Lemma 8, conditional form: the sandbox weakly dominates after $h$ on the continuation event
-- statement:
--   **Conditional version of Lemma 8 (weak dominance after a stopping level).**
--
--   Let $L$ be finite, let $\bar\ell$ be a $\mathcal G$-stopping level and $\varphi^*=\varphi^{\bar\ell}$ the adaptive sandbox it induces. Let $\varphi\in\Phi$ be a progressively measurable mechanism for which the agent's problem (O) always has a largest solution $\ell^*(\varphi,\mathcal F,U)$, and assume:
--
--   1. under $\varphi$ the agent never stops above $\bar\ell$: $\ell^*(\varphi,\mathcal F,U)\le\bar\ell$ a.s. for every learning process $\mathcal F$ and agent preference $U$;
--   2. $h\le\bar\ell$ is a $\mathcal G$-stopping level after which $\varphi$ is pathwise nonincreasing up to the limit: a.s., $\varphi_{l_2}\le\varphi_{l_1}$ whenever $h<l_1\le l_2\le\bar\ell$.
--
--   Then the sandbox weakly conditionally dominates $\varphi$ at $h$ on the continuation event. For every $(\mathcal F,U)$ and every $A\in\mathcal G_h$,
--
--   $$
--   E\big[V(\mu_{\ell^*},\ell^*)\,\mathbf 1_{A\cap\{\ell^*>h\}}\big]\;\le\;E\big[V(\mu_{\ell'},\ell')\,\mathbf 1_{A\cap\{\ell^*>h\}}\big],
--   $$
--
--   where $\ell^*=\ell^*(\varphi,\mathcal F,U)$ and $\ell'$ is the agent's largest optimal continuation from $h$ facing the sandbox.
--
--   This is the weak half of the inductive step in the converse part of Theorem 3: conditional on the agent continuing past $l_k$, a transfer that decreases from $l_k$ up to $\bar\ell$ is weakly dominated by the sandbox. It is the conditional analogue of Lemma 8.
--
--   **Formalization Note** Weak conditional dominance is `CondWeakDom` with the continuation event `contEvent` (§3.3). Finiteness of $L$ is used to show that $\{h<\ell^*\}$ is measurable for the information at $h$.
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2: Lemma 8 and its proof (pp. 63-64), used in the converse part of the proof of Theorem 3 (pp. 71-72, base and inductive steps)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem lemma8_conditional_weak_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsStopLevel S.G ℓbar)
    (hfin : L.carrier.Finite) (φ : L.Lvl → Ω → EReal) (hφp : IsStronglyProgressive S.G φ)
    (hwp : WellPosed S φ)
    (hbelow : ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
      ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω)
    (h : Ω → L.Lvl) (hh : IsStopLevel S.G h) (hhb : ∀ ω, h ω ≤ ℓbar ω)
    (hdec : ∀ᵐ ω ∂M.P, ∀ l1 l2 : L.Lvl, h ω < l1 → l1 ≤ l2 → l2 ≤ ℓbar ω → φ l2 ω ≤ φ l1 ω) :
    CondWeakDom S φ (sandbox ℓbar) h (contEvent S φ h) := by sorry
end RobustTechReg

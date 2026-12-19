-- Prove2me | Theorems.hex_a9.hex_78.Thm_RobustTechReg_theorem3_noinfo_continuation_v2
-- name    : RobustTechReg.theorem3_noinfo_continuation_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:38:21.929171+00:00
-- url     : https://prove2.me/theorems/a97838c2-1f6d-5a4b-9759-d4b2b4fa0ef5
-- title:
--   Time-consistency: an uninformed agent's response to a conditionally dominating deviation is $\bar\ell$
-- statement:
--   This is the first step of both halves of the proof that the adaptive sandbox is time-consistent (Theorem 3): an interim deviation that conditionally dominates the sandbox cannot change what an uninformed agent does.
--
--   Let $\bar\ell$ be the principal's direct-experimentation level, assume the principal's optimal stopping problem has an a.s. unique solution, and let $L$ be finite. Fix a $\mathcal G$-stopping level $h$ and a deviation $\varphi'$ whose continuation problems are well posed. For an agent preference $U\in\mathcal U$, let $\ell'$ be the agent's largest optimal continuation level from $h$ under $\varphi'$, when the agent learns exactly what the principal learns ($F=G$). Write $\varphi^*=\varphi^*(\bar\ell)$ for the sandbox and $\ell^*$ for the agent's stopping level under it.
--
--   1. If $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the continuation event $\{\ell^*>h\}$, then
--   $$
--   \ell'=\bar\ell\quad\text{almost surely on }\{h<\bar\ell\}.
--   $$
--   2. If $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the stopping event $\{\ell^*=h\}$, then
--   $$
--   \ell'=\bar\ell\quad\text{almost surely on }\{h=\bar\ell\}.
--   $$
--
--   Under no extra information the sandbox agent develops exactly $\bar\ell$. So the conditioning events become $\{h<\bar\ell\}$ and $\{h=\bar\ell\}$, which are $\mathcal G_h$-measurable: the principal learns nothing from the agent's choice to stop or continue. Conditional dominance then says that $\ell'$ is at least as good for the principal as $\bar\ell$ on these events. By uniqueness of the principal's optimum, $\ell'$ must coincide with $\bar\ell$ there.
--
--   **Formalization Note** The uninformed agent's learning process is the principal's filtration `⟨S.G, S.G_rc, fun _ => le_rfl⟩`; $\ell'$ is `contLStar` of the deviation from `h`.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3): Case A, pp. 68-69 ('if the agent stops at l0 then l0 must coincide with the limit'), and 'time-consistent upon continuing', pp. 70-71 ('{l* > l0} = {lbar > l0}')

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_noinfo_continuation_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (h : Ω → L.Lvl) (hh : IsStopLevel S.G h)
    (φ : L.Lvl → Ω → EReal) (hwp : ContWellPosed S φ) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v) :
    (CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) →
      ∀ᵐ ω ∂M.P, h ω < ℓbar ω → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω) ∧
    (CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) →
      ∀ᵐ ω ∂M.P, h ω = ℓbar ω → contLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ h ω = ℓbar ω)
 := by sorry
end RobustTechReg

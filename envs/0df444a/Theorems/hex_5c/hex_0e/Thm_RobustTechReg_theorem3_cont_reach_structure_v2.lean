-- Prove2me | Theorems.hex_5c.hex_0e.Thm_RobustTechReg_theorem3_cont_reach_structure_v2
-- name    : RobustTechReg.theorem3_cont_reach_structure_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:05:10.30839+00:00
-- url     : https://prove2.me/theorems/5c0e1740-2e47-58f8-bdd4-a6c754e25f6a
-- title:
--   Time-consistency, continuation case with a reachable infinite subsidy: hard limit after $\bar\ell$ and $\bar\ell$ is the next level after $h$
-- statement:
--   This is a step in the proof that the adaptive sandbox is time-consistent upon continuing (Theorem 3). It treats a deviation $\varphi'$ that can pay an infinite subsidy after the history level.
--
--   Let $L$ be finite and $0<\mu_{0-}<1$. Assume the principal's optimal stopping problem over $\mathcal G$-stopping levels has an a.s. unique solution, and let $\bar\ell$ be its largest version. Let $\varphi^*$ be the adaptive sandbox induced by $\bar\ell$. Let $h$ be a $\mathcal G$-stopping level, and let $\varphi'\in\Phi$ be a mechanism whose continuation problems are well posed. Assume:
--
--   1. $\varphi'$ reaches an infinite subsidy after $h$: there is a $\mathcal G$-stopping level $t$ with $P(h\le t,\ \varphi'_t=-\infty)>0$;
--   2. almost surely some level $l\ge h$ is not prohibited by $\varphi'$;
--   3. $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the continuation event $\{\ell^*(\varphi^*,\mathcal F,U)>h\}$, for every learning process $\mathcal F$ and preference $U$.
--
--   Then almost surely on $\{h<\bar\ell\}$:
--
--   $$
--   \varphi'_l=+\infty\ \text{ for every level } l>\bar\ell,
--   \qquad\text{and}\qquad
--   \bar\ell\le l\ \text{ for every level } l>h .
--   $$
--
--   The first conclusion is the hard limit of Lemma 9 / Corollary 2 in this setting. The second says that $\bar\ell$ is the first level after $h$. Otherwise an agent who learns the bad state at an intermediate level would stop there under the sandbox. An agent facing $\varphi'$ instead keeps the infinite subsidy within reach and continues to $\bar\ell$, so the principal would be strictly worse off.
--
--   **Formalization Note** Infinite subsidies are the value $\bot$ of `EReal`; prohibited levels are $\top$. Weak conditional dominance is `CondWeakDom` with the event `contEvent`.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3, 'time-consistent upon continuing', pp. 70-71, applying the arguments of Lemma 4 (hard limit), Lemma 5 (option, p. 58) and Lemma 9 / Corollary 2 (pp. 69-70) after level ℓ0)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_cont_reach_structure_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ)
    (hreach : ∃ t, IsStopLevel S.G t ∧ M.P {ω | h ω ≤ t ω ∧ φ (t ω) ω = ⊥} ≠ 0)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h)) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → (∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤) ∧
      (∀ l : L.Lvl, h ω < l → ℓbar ω ≤ l) := by sorry
end RobustTechReg

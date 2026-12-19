-- Prove2me | Theorems.hex_78.hex_6c.Thm_RobustTechReg_theorem2_undominated_infsubsidy_q0null_v2
-- name    : RobustTechReg.theorem2_undominated_infsubsidy_q0null_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:05:13.359686+00:00
-- url     : https://prove2.me/theorems/786c534e-dbca-5851-b08e-6c893f480606
-- title:
--   Theorem 2 (undominatedness, finite $L$): infinite subsidies, some level always allowed
-- statement:
--   Let $L$ be finite and $0<\mu_{0-}<1$. Let $\bar\ell$ be the principal's (largest, a.s. unique) optimal direct-experimentation stopping level and $\varphi^*$ the adaptive sandbox it induces ($\varphi^*_s=0$ for $s\le\bar\ell$, $\varphi^*_s=+\infty$ for $s>\bar\ell$). Let $\varphi'\in\Phi$ be an adaptive mechanism such that
--
--   1. $\varphi'$ grants an infinite subsidy somewhere: $P(\varphi'_s=-\infty)>0$ for some $G$-stopping level $s$;
--   2. almost surely some level is not prohibited:
--
--   $$
--   P\bigl(\varphi'_l=+\infty\ \text{for all } l\in L\bigr)=0 .
--   $$
--
--   Then $\varphi'$ does not dominate $\varphi^*$.
--
--   This is the remaining case of `theorem2_undominated_finite_infsubsidy_v2`. When every level is prohibited with positive probability, every agent's objective is $-\infty$ and every agent develops $\max L$; dominance then forces $\bar\ell=\max L$, and an omniscient agent facing the sandbox stops at once in the bad state, which is strictly better for the principal.
-- source:
--   Koh--Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Section 3.2, Theorem 2 (p. 21), and Appendix A.5 (Proof of Theorem 2), "phi* is undominated", for mechanisms taking the value -infinity (cf. Lemma 3 and the remark after it, p. 55).

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem2_undominated_infsubsidy_q0null_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) :
    ¬ ∃ φ, InPhi_v2 S φ ∧ ¬ NoInfSubsidy S φ ∧ M.P {ω | ∀ l : L.Lvl, φ l ω = ⊤} = 0 ∧
      Dominates S φ (sandbox ℓbar) := by sorry
end RobustTechReg

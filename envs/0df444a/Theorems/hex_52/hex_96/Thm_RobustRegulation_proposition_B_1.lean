-- Prove2me | Theorems.hex_52.hex_96.Thm_RobustRegulation_proposition_B_1
-- name    : RobustRegulation.proposition_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:12.744701+00:00
-- url     : https://prove2.me/theorems/52967a6e-6e05-5705-aee1-1d821542ad14
-- title:
--   Proposition B.1 — robust regulatory uncertainty selects a unique constant abatement floor
-- statement:
--   In the Supplemental Appendix B model, there exists a unique $\underline q\in[0,A]$ such that the unique robustly optimal allocation is constant, $q^*(\theta)=\underline q$, modulo $F$-null sets. It is implemented by the extended-real schedule $T^*(q)=0$ for $q\ge\underline q$ and $T^*(q)=+\infty$ for $q<\underline q$. Optimality compares with every measurable allocation induced by an arbitrary common nonlinear schedule.
--
--   Differences from the source:
--   - encoding: Payments take values in ℝ ∪ {+∞}. → Schedules use EReal and are required never to take -∞.; reason: This represents exactly the source codomain and its hard lower constraint.
--   - reading: C : [0,A]×Θ → ℝ₊ with C_q > 0, C_qq > 0, C_qθ > 0 and E_F[C(A,θ)] < ∞ (PDF p. 44). → C is nonnegative, measurable in θ for each q, differentiable in q on [0,A] (one-sided at the endpoints), with C_q > 0, C_qq > 0 and C_qθ > 0 on the interior, and C(A,·) integrable.; reason: Differentiability on [0,A] is what C_q presupposes and measurability is what E_F[C(·,θ)] presupposes; no joint continuity or C² regularity is added.
-- source:
--   arXiv:2603.15832v2, Proposition B.1, Supplemental Appendix pp. SA-6–SA-7, PDF pp. 45–46

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

namespace RobustRegulation

/-- Kang (2026), Proposition B.1, Supplemental Appendix pp. SA-6--SA-7
(PDF pp. 45--46). -/
theorem proposition_B_1 (M : RegulatoryModel) :
    ∃! floor : ℝ, floor ∈ Set.Icc (0 : ℝ) M.A ∧
      let qstar : RegAllocation := fun _ => floor
      UniquelyRegOptimalAllocation M qstar ∧
      InducedBySchedule M (hardFloorSchedule floor) qstar := by sorry

end RobustRegulation

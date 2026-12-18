-- Prove2me | Theorems.hex_4e.hex_6b.Thm_RobustRegulation_proposition_C_1
-- name    : RobustRegulation.proposition_C_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:12.97249+00:00
-- url     : https://prove2.me/theorems/4e6b17c9-b663-513c-9d4c-3a9e0eb23c84
-- title:
--   Proposition C.1 — equal lottery without waiting is robustly optimal
-- statement:
--   In the costly-screening model with $Q\in(0,1)$, positive-density type law, nonnegative waiting times, and capacity $\mathbb E_F[q]\le Q$, the constant lottery and zero wait $(q^*,t^*)=(Q,0)$ is optimal under unknown selection. If the lower type endpoint satisfies $\underline\theta>0$, this mechanism is uniquely optimal up to $F$-null sets in both allocation and waiting time.
--
--   Differences from the source:
--   - encoding: the source's conditional waiting-cost mean is allowed to approach zero as explained in footnote 1 → Lean uses nonnegative integrable conditional means of positive average $\mu$; reason: this exactly includes the limiting class used by the source while keeping the primitive waiting cost itself strictly positive in the interpretation.
-- source:
--   arXiv:2603.15832v2, Proposition C.1, Supplemental Appendix p. SA-10, PDF p. 49

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

namespace RobustRegulation

/-- Kang (2026), Proposition C.1, Supplemental Appendix p. SA-10 (PDF p. 49). -/
theorem proposition_C_1 (M : ScreeningModel) :
    let qstar : ScreeningAllocation := fun _ => M.Q
    let tstar : WaitingTime := fun _ => 0
    ScreeningOptimal M qstar tstar ∧
    (0 < M.lower → UniquelyScreeningOptimal M qstar tstar) := by sorry

end RobustRegulation

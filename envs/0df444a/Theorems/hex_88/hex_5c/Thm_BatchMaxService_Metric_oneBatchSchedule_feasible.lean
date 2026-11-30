-- Prove2me | Theorems.hex_88.hex_5c.Thm_BatchMaxService_Metric_oneBatchSchedule_feasible
-- name    : BatchMaxService.Metric.oneBatchSchedule_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:02:54.370132+00:00
-- url     : https://prove2.me/theorems/885c26ae-01d3-51f7-bd3f-c5fd9a1aab51
-- title:
--   The single-batch offline schedule is feasible
-- statement:
--   For every input $I$, the schedule that waits until the latest arrival time and then, in one service event, walks from the initial site through the locations of all requests and serves all of them in a single batch, is a feasible elective schedule (for the empty input, it is the empty schedule).
--
--   Consequently $\mathrm{OPT}(I)<\infty$, as used in Theorem 5.8.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Section 2 (printed pp. 4-5), Theorem 5.8 (printed p. 18)

import Mathlib
import Definitions.hex_cc.hex_41.Def_BatchMaxService_Metric_RequestInput

namespace BatchMaxService.Metric

/-- The single-batch offline schedule is feasible. -/
theorem oneBatchSchedule_feasible {n : ℕ} [MetricSpace (Fin n)] (I : RequestInput n) :
    Feasible I (oneBatchSchedule I) := by sorry

end BatchMaxService.Metric

-- Prove2me | Theorems.hex_84.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_report_placement
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_report_placement
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T09:24:20.109911+00:00
-- url     : https://prove2.me/theorems/84018641-ff7d-5f6f-af64-54cdd9a1ca1d
-- title:
--   The initialized Bernstein scheduler places all four first-report blocks at their computed entries
-- statement:
--   Locate the root gate, publication gate, normalization code, and restoration code in the final instruction list.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_initial_report_placement :
  ∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := entry+schedulerBodyLength decomposer+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer child)
      (schedulerRegisters decomposer child) schedulerRetireHandler schedulerReconcileHandler
    let base := (bernsteinSchedulerProgram C K samplingK d decomposer true).length
    let normalize := base+4
    let scan := schedulerInitialReportCode normalize loc.prepass
    let restore := normalize+scan.length
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    SchedulerBlockAt P base [.core (.natConst 8 0),.core (.natBranch 63 8 normalize loc.prepass)] ∧
    SchedulerBlockAt P (base+2) [.core (.natConst 8 1),.core (.natBranch 63 8 restore loc.publish)] ∧
    SchedulerBlockAt P normalize (scan.map .core) ∧
    SchedulerBlockAt P restore ((schedulerInitialRestoreCode restore loc.publish).map .core) := by sorry

end AdaptiveRefresh.Main.Reduction

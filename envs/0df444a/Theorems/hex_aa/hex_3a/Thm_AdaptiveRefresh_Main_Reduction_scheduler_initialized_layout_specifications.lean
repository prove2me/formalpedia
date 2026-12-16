-- Prove2me | Theorems.hex_aa.hex_3a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initialized_layout_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initialized_layout_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T11:07:20.296995+00:00
-- url     : https://prove2.me/theorems/aa3abf34-2004-582e-bd65-99f350a2b4a3
-- title:
--   First-report gates preserve the compiled children and place each scheduler handler
-- statement:
--   The initialized program contains the prescribed child views and each coordinator handler. The two installed gates redirect only the first-report branches.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_initialized_layout_specifications :
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let childEntry := entry+schedulerBodyLength decomposer
    let coordinator := childEntry+schedulerBodyLength child
    let targets := schedulerReturnTargets entry decomposer child
    let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
    let gate := (bernsteinSchedulerProgram C K samplingK d decomposer true).length
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    SchedulerBlockAt P coordinator (schedulerDecompositionCallback coordinator gate regs) ∧
    SchedulerBlockAt P loc.retire (schedulerRetireCode loc.retire loc.prepass) ∧
    SchedulerBlockAt P loc.erase (schedulerEraseCode loc.erase loc.resume regs) ∧
    SchedulerBlockAt P loc.birth (schedulerBirthLaunchCode loc.birth childEntry regs) ∧
    SchedulerBlockAt P loc.publish (schedulerPublishCode loc.publish loc.resume regs) ∧
    SchedulerBlockAt P loc.child ((schedulerParkCode loc.child regs).map .core ++
      (schedulerReconcileCode loc.reconcile loc.replay).map .core) ∧
    SchedulerBlockAt P loc.resume ((resumeDispatchCode loc.resume targets).map .core) ∧
    SchedulerBlockAt P loc.prepass ((schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map .core) ∧
    SchedulerBlockAt P loc.replay ((schedulerFrameReplayCode loc.replay (gate+2) loc.erase loc.birth).map .core)) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let start := schedulerInitializedPrefix C K d
    let front := start.length+(schedulerBootCode 0 samplingK 0).length
    let boot := schedulerBootCode start.length samplingK front
    let entry := front+schedulerBodyLength decomposer
    let coord := entry+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coord (schedulerReturnTargets front decomposer child)
      (schedulerRegisters decomposer child) schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    (∃ tail : OnlineProgram, P = compiledSchedulerChild (start++boot) coord decomposer tail) ∧
    (∃ lead tail : OnlineProgram, lead.length = entry ∧ P = compiledSchedulerChild lead loc.child child tail)) := by sorry

end AdaptiveRefresh.Main.Reduction

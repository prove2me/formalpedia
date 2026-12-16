-- Prove2me | Theorems.hex_88.hex_30.Thm_AdaptiveRefresh_Main_Reduction_scheduler_linked_program_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_linked_program_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T09:10:49.272864+00:00
-- url     : https://prove2.me/theorems/88306526-f48a-535c-a4e0-189c553663e8
-- title:
--   The linked Bernstein program installs the two children and coordinator at the prescribed addresses
-- statement:
--   Identify the compiled child views, public yield, and frame passes in the final instruction list. When the boot and coordinator jumps stay past the reserved prefix, the linked code has the prescribed arena form.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_3f.hex_2c.Def_AdaptiveRefresh_Main_Reduction_SchedulerLinkedProgram

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_linked_program_specifications :
  (∀ (C K samplingK d : ℕ) (decomposer additive : OnlineProgram)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let start := schedulerInitializedPrefix C K d
    let entry := start.length+(schedulerBootCode 0 samplingK 0).length
    let child := entry+schedulerBodyLength decomposer
    let base := child+schedulerBodyLength additive
    let targets := schedulerReturnTargets entry decomposer additive
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    let P := scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile true
    ∃ scan replay publish suffix : OnlineProgram,
      scan.length = loc.prepass ∧ replay.length = loc.replay ∧ publish.length = loc.publish ∧
      P = scan ++ (schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map .core ++
        (schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map .core ∧
      P = replay ++ (schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map .core ∧
      P = publish ++ schedulerPublishCode loc.publish loc.resume regs ++ suffix) ∧
  (∀ (C K samplingK d : ℕ) (decomposer additive : OnlineProgram)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let child := entry+schedulerBodyLength decomposer
    let base := child+schedulerBodyLength additive
    let targets := schedulerReturnTargets entry decomposer additive
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    let P := scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile true
    (∃ before after : OnlineProgram, before.length = entry ∧ P = compiledSchedulerChild before base decomposer after) ∧
    (∃ before after : OnlineProgram, before.length = child ∧ P = compiledSchedulerChild before loc.child additive after)) ∧
  (∀ (C K samplingK d : ℕ)
    (decomposer additive : OnlineProgram) (regs : List (Bool × ℕ))
    (retire reconcile : SchedulerEditHandler) (normalize : Bool)
    (wellPlaced :
      let start := schedulerInitializedPrefix C K d
      let entry := start.length+(schedulerBootCode 0 samplingK 0).length
      let boot := schedulerBootCode start.length samplingK entry
      let childEntry := entry+schedulerBodyLength decomposer
      let coordinator := schedulerCoordinatorProgram (childEntry+schedulerBodyLength additive) childEntry
        (schedulerReturnTargets entry decomposer additive) regs retire reconcile normalize
      ∀ op ∈ boot ++ coordinator, SchedulerTargetsAtLeast start.length op),
    ∃ continuation, unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile normalize) := by sorry

end AdaptiveRefresh.Main.Reduction

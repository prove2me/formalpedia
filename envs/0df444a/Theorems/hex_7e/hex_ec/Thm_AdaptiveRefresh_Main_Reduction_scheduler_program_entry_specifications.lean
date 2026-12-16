-- Prove2me | Theorems.hex_7e.hex_ec.Thm_AdaptiveRefresh_Main_Reduction_scheduler_program_entry_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_program_entry_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T09:31:14.606489+00:00
-- url     : https://prove2.me/theorems/7eece516-3766-538a-a2e6-3fdbe940108b
-- title:
--   The concrete Bernstein scheduler enters the linked dense RAM program
-- statement:
--   Every continuation branch stays past the reserved prefix. The resulting program is exactly the dense branch executed by the unweighted scheduler.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_3f.hex_2c.Def_AdaptiveRefresh_Main_Reduction_SchedulerLinkedProgram

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_program_entry_specifications :
  (∀ (lower base : ℕ) (targets : List ℕ) (placed : lower ≤ base)
    (inside : ∀ target ∈ targets, lower ≤ target),
    ∀ op ∈ (resumeDispatchCode base targets).map OnlineInstruction.core, SchedulerTargetsAtLeast lower op) ∧
  (∀ (base dispatch : ℕ) (regs : List (Bool × ℕ))
    (advance : base < dispatch),
    ∀ op ∈ (schedulerParkCode base regs).map OnlineInstruction.core ++
      (schedulerReconcileCode (base+14*regs.length+24) dispatch).map OnlineInstruction.core,
      SchedulerTargetsAtLeast (base+1) op) ∧
  (∀ (base dispatch : ℕ) (regs : List (Bool × ℕ)) (advance : base < dispatch),
    ∀ op ∈ schedulerDecompositionCallback base dispatch regs, SchedulerTargetsAtLeast (base+1) op) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram)
    (normalize : Bool),
    ∃ continuation, unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      bernsteinSchedulerProgram C K samplingK d decomposer normalize) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram)
    (normalize : Bool),
    ∃ dense, unweightedSchedulerProgram dense = bernsteinSchedulerProgram C K samplingK d decomposer normalize) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let start := schedulerInitializedPrefix C K d
    let entry := start.length+(schedulerBootCode 0 samplingK 0).length
    entry+schedulerBodyLength decomposer+schedulerBodyLength child ≤
      (bernsteinSchedulerProgram C K samplingK d decomposer true).length) ∧
  (∀ {lower base finish remove erase birth : ℕ}
    (placed : lower ≤ base) (endTarget : lower ≤ finish) (removeTarget : lower ≤ remove)
    (eraseTarget : lower ≤ erase) (birthTarget : lower ≤ birth),
    ∀ op ∈ (schedulerEditDispatchCode base finish remove erase birth).map OnlineInstruction.core,
      SchedulerTargetsAtLeast lower op) := by sorry

end AdaptiveRefresh.Main.Reduction

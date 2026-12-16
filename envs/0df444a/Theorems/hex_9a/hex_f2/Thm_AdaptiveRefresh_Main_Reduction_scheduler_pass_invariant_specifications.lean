-- Prove2me | Theorems.hex_9a.hex_f2.Thm_AdaptiveRefresh_Main_Reduction_scheduler_pass_invariant_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_pass_invariant_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T11:42:08.657788+00:00
-- url     : https://prove2.me/theorems/9af23d81-b42a-5296-8a21-eebaca7b839a
-- title:
--   The scheduler starts with an empty ledger and preserves batch semantics across both passes
-- statement:
--   An empty machine ledger establishes the pass invariant. If the individual scan and replay handlers preserve it, the full normalized replay reaches the same batches as the original edit sequence.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_3c.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerPassInvariant

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_pass_invariant_specifications :
  (∀ (regs : List (Bool × ℕ)) (entry childPC bits floor : ℕ)
    (rows : Graph) (edits : List PieceEdit) (s : InteractionState) (emptyOutput : s.machine.nm 0 = 0)
    (emptyBank : ∀ i, (∀ j, i ≠ 8*j+5) → contextBankView s.machine.nm floor bits 0 i = 0)
    (unallocated : s.machine.nr 59 = 2)
    (pc : s.machine.pc = entry) (live : s.machine.halted = false) (running : s.done = false)
    (buffer : readOutput (activeChildState s.machine childPC) = rows)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (stride : s.machine.nr 12 = 2*2^bits) (count : s.machine.nr 60 = rows.length)
    (cursor : s.machine.nr 28 = physicalChildCell s.machine 1)
    (decoded : decodeEdits rows.length rows = some edits) (room : 1 < 2^bits),
    Nonempty (SchedulerPassInvariant regs entry childPC bits 1 floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s)) ∧
  (∀ (regs : List (Bool × ℕ)) (entry childPC bits floor : ℕ)
    (rows : Graph) (edits : List PieceEdit) (s : InteractionState) (empty : SchedulerEmptyLedger s.machine)
    (pc : s.machine.pc = entry) (live : s.machine.halted = false) (running : s.done = false)
    (buffer : readOutput (activeChildState s.machine childPC) = rows)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (stride : s.machine.nr 12 = 2*2^bits) (count : s.machine.nr 60 = rows.length)
    (cursor : s.machine.nr 28 = physicalChildCell s.machine 1)
    (decoded : decodeEdits rows.length rows = some edits) (room : 1 < 2^bits),
    Nonempty (SchedulerPassInvariant regs entry childPC bits 1 floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s)) ∧
  (∀ {State : Type*} (step : State → State) (machine : State → InteractionState)
    (regs : List (Bool × ℕ)) (prepass replay childPC bits root floor : ℕ) (rows : Graph)
    (edits : List PieceEdit)
    (batches : List PieceBatch) (start : State)
    (scanExtra : ∀ scan suffix s, SchedulerPassInvariant regs prepass childPC bits root floor rows scan suffix (machine s) → Prop)
    (replayExtra : ∀ scan suffix s, SchedulerPassInvariant regs replay childPC bits root floor rows scan suffix (machine s) → Prop)
    (initial : ∃ ready, scanExtra ⟨frameRecordCount edits,(fun _ => 0),batches⟩ edits start ready)
    (scanOne : ∀ scan edit rest s ready,
      scanExtra scan (edit::rest) s ready →
      ∃ ticks, ∃ next,
        scanExtra (advanceFrameScan scan edit) rest (step^[ticks] s) next)
    (restart : ∀ ranks survivors s ready,
      scanExtra ⟨0,ranks,survivors⟩ [] s ready →
      ∃ ticks, ∃ next,
        replayExtra ⟨frameRecordCount edits,ranks,survivors⟩ edits (step^[ticks] s) next)
    (replayOne : ∀ scan edit rest s ready,
      scan.ranks = (fun key => lastRemovalRank key (edit::rest)) →
      replayExtra scan (edit::rest) s ready →
      ∃ ticks, ∃ next, replayExtra (advanceFrameReplay scan edit) rest (step^[ticks] s) next),
    ∃ ticks, ∃ ready,
      replayExtra ⟨0,(fun _ => 0),edits.foldl advancePieceBatches batches⟩ [] (step^[ticks] start) ready) := by sorry

end AdaptiveRefresh.Main.Reduction

-- Prove2me | Theorems.hex_4a.hex_db.Thm_AdaptiveRefresh_Main_Reduction_scheduler_first_replay_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_first_replay_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T11:13:17.210486+00:00
-- url     : https://prove2.me/theorems/4adb744e-27ec-5121-94a3-a84a40e43647
-- title:
--   The first scheduled frame reaches replay with its original tape and exact removal ranks
-- statement:
--   The installed scheduler scans the first decoded frame within the work bound, then reopens its cursor with the empty directory, the computed removal ranks, and the original activation tapes.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_74.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerPrepassExecution
import Definitions.hex_3f.hex_2c.Def_AdaptiveRefresh_Main_Reduction_SchedulerLinkedProgram
import Definitions.hex_af.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_first_replay_specifications :
  (∀ {State Acc Edit : Type*} (step : State → State)
    (advance : Acc → Edit → Acc) (invariant : Acc → List Edit → State → Prop)
    (charge : Edit → ℕ)
    (one : ∀ batches edit edits s, invariant batches (edit::edits) s →
      ∃ ticks ≤ charge edit, invariant (advance batches edit) edits (step^[ticks] s))
    (batches : Acc) (edits : List Edit) (s : State)
    (initial : invariant batches edits s),
    ∃ ticks ≤ (edits.map charge).sum,
      invariant (edits.foldl advance batches) [] (step^[ticks] s)) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*s.machine.nr 2+25
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = replay ∧ t.machine.halted = false ∧
    t.machine.nr 60 = (readOutput (activeChildState s.machine childPC)).length ∧
    t.machine.nr 28 = physicalChildCell s.machine 1 ∧ t.machine.nr 12 = 2*2^s.machine.nr 2 ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (scan : FrameScanState) (edit : PieceEdit)
    (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFirstScan pre.length childPC bits root floor rows scan (edit::rest) s),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ 8*bits+52,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      SchedulerFirstScan pre.length childPC bits root floor rows (advanceFrameScan scan edit) rest t ∧
      t.history = s.history) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (edits : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFirstScan pre.length childPC bits root floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ edits.length*(8*bits+52),
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      SchedulerFirstScan pre.length childPC bits root floor rows ⟨0,(fun key => lastRemovalRank key edits),[]⟩ [] t ∧
        t.history = s.history) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (edits : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFirstScan pre.length childPC bits root floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s)
    (decoded : decodeEdits rows.length rows = some edits),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ rows.length*(8*bits+52)+(8*bits+25),
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      SchedulerFrameCursor replay childPC bits root floor rows edits t ∧
      t.history = s.history ∧
      (∀ key, t.machine.nm (pieceContextAddress t.machine key) = 0) ∧
      ∀ key, t.machine.nm (frameRemovalAddress bits floor key) = lastRemovalRank key edits) ∧
  (∀ (pre post : OnlineProgram)
    (retire replay childPC bits root floor slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (edits : List PieceEdit) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape)
    (ready : SchedulerFirstScan pre.length childPC bits root floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s)
    (decoded : decodeEdits rows.length rows = some edits),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ ticks ≤ rows.length*(8*bits+52)+(8*bits+25),
      let t := routed^[ticks] (s,tapes)
      SchedulerFrameCursor replay childPC bits root floor rows edits t.1 ∧ t.2 = tapes ∧
      (∀ key, t.1.machine.nm (pieceContextAddress t.1.machine key) = 0) ∧
      ∀ key, t.1.machine.nm (frameRemovalAddress bits floor key) = lastRemovalRank key edits) ∧
  (∀ (C K samplingK d n m T slots childPC bits root floor : ℕ)
    (decomposer additive : OnlineProgram) (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (rows : Graph) (edits : List PieceEdit) (active : 0 < root) (fits : root < 2^bits)
    (decoded : decodeEdits rows.length rows = some edits),
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let base := entry+schedulerBodyLength decomposer+schedulerBodyLength additive
    let loc := schedulerCoordinatorLocations base (schedulerReturnTargets entry decomposer additive) regs retire reconcile
    let P := scheduledUnweightedProgram C K samplingK d decomposer additive regs retire reconcile true
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    SchedulerFirstScan loc.prepass childPC bits root floor rows ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s →
    ∃ ticks ≤ rows.length*(8*bits+52)+(8*bits+25),
      let t := routed^[ticks] (s,tapes)
      SchedulerFrameCursor loc.replay childPC bits root floor rows edits t.1 ∧ t.2 = tapes ∧
      (∀ key, t.1.machine.nm (pieceContextAddress t.1.machine key) = 0) ∧
      ∀ key, t.1.machine.nm (frameRemovalAddress bits floor key) = lastRemovalRank key edits) := by sorry

end AdaptiveRefresh.Main.Reduction

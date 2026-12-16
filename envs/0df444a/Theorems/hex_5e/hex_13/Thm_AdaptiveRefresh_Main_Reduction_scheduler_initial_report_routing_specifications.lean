-- Prove2me | Theorems.hex_5e.hex_13.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_report_routing_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_report_routing_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T13:50:18.037747+00:00
-- url     : https://prove2.me/theorems/5e134bb2-298f-5f50-b2b6-6468a5ac352d
-- title:
--   First-report normalization preserves the random tapes and calibration registers
-- statement:
--   The normalized report is ready for replay after an execution confined to its handler, and the saved input report, routed tapes, and calibration registers have the stated frame.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_3c.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerPassInvariant
import Definitions.hex_68.hex_de.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootReportRestore
import Definitions.hex_dc.hex_cb.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReplayInput

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup

theorem scheduler_initial_report_routing_specifications :
  (∀ (pre post : OnlineProgram)
    (replay childPC bits floor slots n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (edits : List PieceEdit) (final : List ExpanderPiece)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (source : SchedulerFrameCursor pre.length childPC bits 1 floor rows edits s)
    (decoded : decodeEdits rows.length rows = some edits)
    (editsValid : applyPieceEdits [] edits = some final)
    (empty : SchedulerEmptyLedger s.machine)
    (space : rows.length+4 ≤ 2^bits),
    let P := pre++(schedulerInitialReportCode pre.length replay).map .core++post
    let pieces := edits.foldl advancePieceBatches []
    let step := optionalSchedulerDraw (schedulerDrawStates P)
      (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q)
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ ticks ≤ 4*bits+24+7*(3*rows.length+1)+((8*bits+54)*edits.length+2)+
        7+((edits.map fun e => (8*bits+60)*pieceEditRecords e).sum+2)+7,
      let t := step^[ticks] (s,tapes)
      SchedulerInitialReplayInput replay childPC bits floor pieces t.1 ∧
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧ t.1.machine.nr 63 = 1 ∧
      SchedulerSavedInitialReport s.machine t.1.machine ∧
      (∀ ctx < 2^bits-2-rows.length, 2 ≤ ctx → ∀ j,
        contextBankView t.1.machine.nm floor bits ctx j = 0 ∧
        contextBankView t.1.machine.rm floor bits ctx j = 0) ∧
      (∀ i < floor, t.1.machine.nm i = s.machine.nm i ∧ t.1.machine.rm i = s.machine.rm i) ∧
      (∀ i < ticks, let q := (step^[i] (s,tapes)).1
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+(schedulerInitialReportCode pre.length replay).length) ∧
      (∀ r ∈ ([38,41,57,58,61] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧ t.1.machine.rr 62 = s.machine.rr 62) ∧
  (∀ (bits : ℕ) (edits : List PieceEdit)
    {backup collect emit restore total : ℕ}
    (backupCost : backup ≤ 24+4*bits+7*(3*frameRecordCount edits+1))
    (collectCost : collect ≤ 16*bits+52+(edits.map fun e => (16*bits+120)*pieceEditRecords e).sum)
    (emitCost : emit ≤ 20+(edits.map fun e => (8*bits+60)*pieceEditRecords e).sum)
    (restoreCost : restore ≤ 60+16*bits+7*(3*frameRecordCount edits+1))
    (totalCost : total ≤ backup+collect+emit+restore+4),
    total ≤ 512*(bits+1)*(frameRecordCount edits+1)) ∧
  (∀ {entry childPC bits floor : ℕ}
    {pieces : List PieceBatch} {s : InteractionState}
    (ready : SchedulerInitialReplayInput entry childPC bits floor pieces s)
    (room : 1 < 2^bits)
    (regs : List (Bool × ℕ)),
    let rows := readOutput (activeChildState s.machine childPC)
    let edits := initialSamplerEdits pieces
    Nonempty (SchedulerPassInvariant regs entry childPC bits 1 floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s)) := by sorry

end AdaptiveRefresh.Main.Reduction

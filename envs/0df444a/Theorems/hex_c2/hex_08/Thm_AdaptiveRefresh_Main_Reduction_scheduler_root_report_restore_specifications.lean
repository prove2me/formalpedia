-- Prove2me | Theorems.hex_c2.hex_08.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_report_restore_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_root_report_restore_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T13:04:16.431728+00:00
-- url     : https://prove2.me/theorems/c2083a36-311c-5c06-9e5b-622579814c06
-- title:
--   The first-report restoration preserves the live children and random tapes
-- statement:
--   The handler restores the parked decomposer and reaches publication with the same live child slots, paused states, and random tapes.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_68.hex_de.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootReportRestore

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup

theorem scheduler_root_report_restore_specifications :
  (∀ {origin s t : ArithmeticState}
    (saved : SchedulerSavedInitialReport origin s)
    (width : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (natRoot : contextBankView t.nm (s.nr 56) (s.nr 2) 1 = contextBankView s.nm (s.nr 56) (s.nr 2) 1)
    (realRoot : contextBankView t.rm (s.nr 56) (s.nr 2) 1 = contextBankView s.rm (s.nr 56) (s.nr 2) 1)
    (shadow : let slot := 2^s.nr 2-1
      contextBankView t.nm (s.nr 56) (s.nr 2) slot = contextBankView s.nm (s.nr 56) (s.nr 2) slot),
    SchedulerSavedInitialReport origin t) ∧
  (∀ (P pre post : OnlineProgram) (publish slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (origin root : ArithmeticState)
    (regs : List (Bool × ℕ)) (batches : List PieceBatch)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (rootParked : StoredChild regs (atContext origin 1) root)
    (saved : SchedulerSavedInitialReport origin s.machine)
    (layout : P = pre++(schedulerInitialRestoreCode pre.length publish).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (space : 3 ≤ 2^s.machine.nr 2)
    (outputBelowFloor : 3*s.machine.nm 0 < s.machine.nr 56)
    (metadataBelowFloor : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56),
    let count := origin.nm (initialReportCell (origin.nr 2) (origin.nr 56) 1 0)
    let ticks := 12*s.machine.nr 2+46+7*(3*count+1)
    let run := onlineStep P n m 0 T ε G false S ω
    let t := run^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = publish ∧ t.machine.halted = false ∧ t.machine.nr 63 = 2 ∧
      (∃ next : SchedulerLiveLedger regs batches t.machine, next.paused = ledger.paused ∧ next.slot = ledger.slot) ∧
      StoredChild regs (atContext t.machine 1) root ∧
      SchedulerRootRestoreFrame s.machine t.machine ∧
      (optionalSchedulerDraw (schedulerDrawStates P) (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q)
        (fun q => popActivationTape (schedulerActiveSlot slots q)))^[ticks] (s,tapes) = (t,tapes)) := by sorry

end AdaptiveRefresh.Main.Reduction

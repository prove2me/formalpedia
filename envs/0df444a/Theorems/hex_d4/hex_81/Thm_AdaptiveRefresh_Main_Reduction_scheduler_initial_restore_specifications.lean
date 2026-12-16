-- Prove2me | Theorems.hex_d4.hex_81.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_restore_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_restore_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T12:11:56.943952+00:00
-- url     : https://prove2.me/theorems/d481aaf5-17a3-5b30-b84c-4cb3b66cb8a6
-- title:
--   The first-report gates publish the right output and restore the original decomposer report
-- statement:
--   The gates choose the correct continuation. The restore block reinstates the saved decomposer fields and preserves unrelated state.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1150000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialOutputFinish from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem scheduler_initial_restore_specifications :
  (∀ (P pre post : OnlineProgram) (replay n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialOutputFinish replay).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let r := Function.update (Function.update (Function.update (Function.update (Function.update s.machine.nr
      28 (s.machine.nr 54+s.machine.nr 12)) 8 0) 60 (s.machine.nr 62)) 63 1) 1 1
    let q := {s.machine with pc := replay,nr := r,nm := Function.update s.machine.nm (s.machine.nr 54) (s.machine.nr 62)}
    (onlineStep P n m 0 T ε G false S ω)^[7] s = {s with machine := q,work := s.work+7}) ∧
  (∀ (P pre post : OnlineProgram) (publish n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (origin : ℕ → ℕ)
    (layout : P = pre++(schedulerInitialRestoreCode pre.length publish).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (space : 3 ≤ 2^s.machine.nr 2)
    (backup : ∀ i < 3*s.machine.nm (initialReportCell (s.machine.nr 2) (s.machine.nr 56) (2^s.machine.nr 2-1) 0)+1,
      s.machine.nm (initialReportCell (s.machine.nr 2) (s.machine.nr 56) (2^s.machine.nr 2-1) i) =
        origin (initialReportCell (s.machine.nr 2) (s.machine.nr 56) 1 i))
    (outside : ∀ j, (∀ i < 3*s.machine.nm (initialReportCell (s.machine.nr 2) (s.machine.nr 56) (2^s.machine.nr 2-1) 0)+1,
          j ≠ childDataCell i) →
      s.machine.nm (contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+j)) =
        origin (contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+j))),
    let bits := s.machine.nr 2
    let floor := s.machine.nr 56
    let count := 3*s.machine.nm (initialReportCell bits floor (2^bits-1) 0)+1
    let ticks := 12*bits+46+7*count
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = publish ∧
      t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
      t.machine.nr 63 = 2 ∧ t.machine.rm = s.machine.rm ∧ t.machine.nr 57 = s.machine.nr 57 ∧
      t.machine.nr 59 = s.machine.nr 59 ∧
      contextBankView t.machine.nm floor bits 1 = contextBankView origin floor bits 1 ∧
      (∀ a, (∀ i < count, a ≠ initialReportCell bits floor 1 i) → t.machine.nm a = s.machine.nm a) ∧
      (∀ j ∈ ([38,41,58,61] : List ℕ), t.machine.nr j = s.machine.nr j) ∧ t.machine.rr 62 = s.machine.rr 62) ∧
  (∀ (P pre post : OnlineProgram)
    (cutoff first later n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ [.core (.natConst 8 cutoff),.core (.natBranch 63 8 first later)] ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let q := {s.machine with
      pc := if s.machine.nr 63 ≤ cutoff then first else later
      nr := Function.update s.machine.nr 8 cutoff}
    (onlineStep P n m 0 T ε G false S ω)^[2] s = {s with machine := q,work := s.work+2}) := by sorry

end AdaptiveRefresh.Main.Reduction

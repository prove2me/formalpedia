-- Prove2me | Theorems.hex_75.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_execution_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_frame_execution_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T08:42:06.235616+00:00
-- url     : https://prove2.me/theorems/7501b6e1-826c-5335-a24f-47a6d71048b6
-- title:
--   Online execution of the scheduler frame scan and replay blocks
-- statement:
--   The decomposer callback enters the edit scan with a stored context and exact frame cursor. The online prepass and replay blocks update only their prescribed registers and removal-mark cells.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private rememberRemaining from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private markRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable

theorem scheduler_frame_execution_specifications :
  (∀ (pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let P := pre ++ rememberRemaining.map OnlineInstruction.core ++ post
    let regs := Function.update (Function.update s.machine.nr 8 0) 50 (s.machine.nr 60)
    let machine := {s.machine with pc := pre.length+2, nr := regs}
    (onlineStep P n m 0 T ε G false S ω)^[2] s = {s with machine := machine,work := s.work+2}) ∧
  (∀ (P pre post : OnlineProgram) (again retire n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (markRemoval pre.length again retire).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2),
    let ticks := 8*s.machine.nr 2+36
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27)
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if s.machine.nm (pieceContextAddress s.machine (s.machine.nr 27)) = 0 then again else retire) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = s.machine.nr 27 ∧
    t.machine.nm = Function.update s.machine.nm address (s.machine.nr 50) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧
    (∀ j, 8 < j → j ≠ 26 → j ≠ 49 → j ≠ 27 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (skip handler n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (replayIfSurvives pre.length skip handler).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2),
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27))
    let ticks := 4*s.machine.nr 2+18+(if mark = 0 then 2 else 3)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 50 then skip else handler) ∧
    t.machine.halted = false ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.machine.nr j = s.machine.nr j) ∧
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (replayRemoval pre.length again).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2)
    (bound : s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27)) ≤
      s.machine.nr 50),
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27)
    let last := s.machine.nm address = s.machine.nr 50
    let ticks := if last then 8*s.machine.nr 2+40 else 4*s.machine.nr 2+20
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
    t.machine.nm = (if last then Function.update s.machine.nm address 0 else s.machine.nm) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.machine.nr j = s.machine.nr j) ∧
  (∀ (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (dispatch childPC n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (hp : s.machine.pc = pre.length) (live : s.machine.halted = false)
    (running : s.done = false) (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (room : metadataHead s.machine+9 ≤ s.machine.nr 56),
    let P := pre ++ schedulerDecompositionCallback pre.length dispatch regs ++ post
    let ticks := regs.length*(4*s.machine.nr 2+11)+24+(2*(4*s.machine.nr 2+6)+8)+3
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = dispatch ∧ t.machine.halted = false ∧
    StoredChild regs t.machine (activeChildState s.machine childPC) ∧
    t.machine.nr 60 = (readOutput (activeChildState s.machine childPC)).length ∧
    t.machine.nr 28 = physicalChildCell s.machine 1 ∧ t.machine.nr 12 = 2*2^s.machine.nr 2 ∧
    t.machine.nr 61 = 2*2^s.machine.nr 2 ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    (∀ i < s.machine.nr 56, i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ i →
      t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    (∀ i, 0 < s.machine.nr 1 → (∀ k, i ≠ 8*k+5) →
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i) ∧
    (∀ j, j ∈ ([38,41,57,58,59,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) = s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
    (∀ ctx < 2^s.machine.nr 2, ctx ≠ s.machine.nr 1 → 0 < ctx → ∀ i,
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
    t.machine.rr 62 = s.machine.rr 62) := by sorry

end AdaptiveRefresh.Main.Reduction

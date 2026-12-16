-- Prove2me | Theorems.hex_54.hex_05.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_table_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_frame_table_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T08:18:53.453843+00:00
-- url     : https://prove2.me/theorems/540568ee-80d1-5c03-9ec9-0f470ba9fd3c
-- title:
--   Correctness of the RAM frame scan and replay blocks
-- statement:
--   The mark table occupies separate memory cells, the prepass records the selected removal, and replay clears or uses each mark while preserving the required state.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction
open private removalKeyCode from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private removalAccessTail from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private skipBirthInput from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private skipBirthTail from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private rememberRemaining from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private markRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

theorem scheduler_frame_table_specifications :
  (∀ (bits base : ℕ),
    Function.Injective (frameRemovalAddress bits base)) ∧
  (∀ (s : ArithmeticState) (key index : ℕ),
    frameRemovalAddress (s.nr 2) (s.nr 56) key ≠ pieceDirectoryAddress s index) ∧
  (∀ (s : ArithmeticState) (key nodeSlot row field i ctx cell : ℕ)
    (active : 0 < ctx) (fits : ctx < 2^s.nr 2),
    let a := frameRemovalAddress (s.nr 2) (s.nr 56) key
    a ≠ pieceDirectoryAddress s i ∧
    a ≠ ledgerRowAddress (s.nr 2) (s.nr 56) nodeSlot row field ∧
    a ≠ ledgerOwnerAddress (s.nr 2) (s.nr 56) i ∧
    a ≠ ledgerLogAddress (s.nr 2) (s.nr 56) i ∧
    a ≠ contextAddress (s.nr 2) ctx (s.nr 56+cell)) ∧
  (∀ (s : ArithmeticState) (key value index : ℕ),
    Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value (pieceContextAddress s index) =
      s.nm (pieceContextAddress s index)) ∧
  (∀ (s : ArithmeticState) (key value : ℕ) (marks : ℕ → ℕ)
    (same : ∀ index, s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) index) = marks index)
    (index : ℕ),
    Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value
        (frameRemovalAddress (s.nr 2) (s.nr 56) index) = Function.update marks key value index) ∧
  (∀ (s : ArithmeticState) (key value ctx : ℕ)
    (active : 0 < ctx) (fits : ctx < 2^s.nr 2),
    contextBankView (Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
      (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx) ∧
  (∀ {s t : ArithmeticState} (key value pc : ℕ)
    (nat : t.nm = Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
    (real : t.rm = s.rm) (slot : t.nr 1 = s.nr 1) (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (active : 0 < s.nr 1) (fits : s.nr 1 < 2^s.nr 2),
    readOutput (activeChildState t pc) = readOutput (activeChildState s pc)) ∧
  (∀ (s : ArithmeticState) (store : Bool)
    (pc : s.pc = 0) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2),
    let t := (arithmeticStep (frameRemovalAccessCode store))^[4*s.nr 2+18] s
    let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
    t.pc = 21 ∧ t.halted = false ∧ t.nr 4 = address ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.nr j = s.nr j) ∧
      (if store then t.nm = Function.update s.nm address (s.nr 26)
       else t.nm = s.nm ∧ t.nr 26 = s.nm address)) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false),
    let t := (arithmeticStep skipBirthPayloadCode)^[4*s.nr 2+12] s
    t.pc = 15 ∧ t.halted = false ∧ t.nr 28 = s.nr 28+(s.nr 10+s.nr 11)*(3*(2*2^s.nr 2)) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.nr j = s.nr j) ∧
  (∀ (base : ℕ) (s : ArithmeticState)
    (pc : s.pc = base) (live : s.halted = false),
    let code := List.replicate base .halt ++ rememberRemaining
    (arithmeticStep code)^[2] s =
      {s with pc := base+2, nr := Function.update (Function.update s.nr 8 0) 50 (s.nr 60)}) ∧
  (∀ (s : ArithmeticState) (base again retire : ℕ)
    (pc : s.pc = base) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2),
    let code := List.replicate base .halt ++ markRemoval base again retire
    let t := (arithmeticStep code)^[8*s.nr 2+36] s
    let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
    t.pc = (if s.nm (pieceContextAddress s (s.nr 27)) = 0 then again else retire) ∧
    t.halted = false ∧ t.nr 27 = s.nr 27 ∧
    t.nm = Function.update s.nm address (s.nr 50) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧
    (∀ j, 8 < j → j ≠ 26 → j ≠ 49 → j ≠ 27 → t.nr j = s.nr j)) ∧
  (∀ (base replay childPC : ℕ) (s : ArithmeticState)
    (pc : s.pc = base) (live : s.halted = false),
    let code := List.replicate base .halt ++ contextFrameStartCode.map (relocateBranch base) ++ [.jump replay]
    let t := (arithmeticStep code)^[8*s.nr 2+21] s
    t.pc = replay ∧ t.halted = false ∧ t.nr 60 = (readOutput (activeChildState s childPC)).length ∧
    t.nr 28 = physicalChildCell s 1 ∧ t.nr 12 = 2*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState) (base again : ℕ)
    (pc : s.pc = base) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2)
    (bound : s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)) ≤ s.nr 50),
    let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
    let last := s.nm address = s.nr 50
    let ticks := if last then 8*s.nr 2+40 else 4*s.nr 2+20
    let t := (arithmeticStep (List.replicate base .halt ++ replayRemoval base again))^[ticks] s
    t.pc = again ∧ t.halted = false ∧
      t.nm = (if last then Function.update s.nm address 0 else s.nm) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState) (base skip handler : ℕ)
    (pc : s.pc = base) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2),
    let mark := s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27))
    let ticks := 4*s.nr 2+18+(if mark = 0 then 2 else 3)
    let code := List.replicate base .halt ++ replayIfSurvives base skip handler
    let t := (arithmeticStep code)^[ticks] s
    t.pc = (if 0 < mark ∧ mark < s.nr 50 then skip else handler) ∧ t.halted = false ∧
    t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.nr j = s.nr j) ∧
  (∀ (base retire replay : ℕ),
    (schedulerFramePrepassCode base retire replay).length = 113) ∧
  (∀ (base publish erase birth : ℕ),
    (schedulerFrameReplayCode base publish erase birth).length = 138) := by sorry

end AdaptiveRefresh.Main.Reduction

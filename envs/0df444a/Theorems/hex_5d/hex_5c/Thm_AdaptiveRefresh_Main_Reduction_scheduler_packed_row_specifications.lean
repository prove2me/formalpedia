-- Prove2me | Theorems.hex_5d.hex_5c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_packed_row_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_packed_row_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T22:38:38.697952+00:00
-- url     : https://prove2.me/theorems/5d5ca48a-7895-57d1-a464-9c2706464807
-- title:
--   Correctness of packed row updates and context row reads
-- statement:
--   The scratch-register routines perform the stated packed updates and preserve coordinator registers. The row reader returns the selected child output edge and advances the row cursors.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows

set_option autoImplicit false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation

open private packedView scratchPackedInstruction supportedPacked from Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_packed_row_specifications :
  (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1),
    let t := (arithmeticStep schedulerPackedInsert)^[14] s
    let count := s.nm 0
    let row := exactOutputHead count
    t.pc = 14 ∧ t.halted = false ∧
      t.nm = Function.update (Function.update (Function.update (Function.update
        (Function.update s.nm row (s.nr 3)) (row+1) (s.nr 8)) (row+1+1) (s.nr 9))
        (s.nr 30) (count+1)) 0 (count+1) ∧
      t.rm = Function.update s.rm count (s.rr 0)) ∧
  (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1),
    let t := (arithmeticStep schedulerPackedDelete)^[28] s
    let tail := s.nm 0-1
    let pos := s.nm (s.nr 30)
    let tailHead := exactOutputHead tail
    let dest := exactOutputHead (pos-1)
    t.pc = 28 ∧ t.halted = false ∧
      t.nm = Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s.nm dest (s.nm tailHead)) (dest+1) (s.nm (tailHead+1)))
        (dest+1+1) (s.nm (tailHead+1+1))) (s.nr 32) pos) 0 tail) (s.nr 30) 0 ∧
      t.rm = Function.update s.rm (pos-1) (s.rm tail)) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1)
    (outside : 3*(s.nm 0+1) < s.nr 30),
    readOutput ((arithmeticStep schedulerPackedInsert)^[14] s) =
      readOutput s ++ [⟨s.nr 3,s.nr 8,s.nr 9,s.rr 0⟩]) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1)
    (slot : ℕ) (pos : s.nm (s.nr 30) = slot+1) (inside : slot < s.nm 0)
    (outsideVictim : 3*s.nm 0 < s.nr 30) (outsideTail : 3*s.nm 0 < s.nr 32),
    let t := (arithmeticStep schedulerPackedDelete)^[28] s
    (readOutput t).length = s.nm 0-1 ∧
      ∀ i < s.nm 0-1,
        (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]?) ∧
  (∀ (s : ArithmeticState),
    packedView ((arithmeticStep scratchPackedInsert)^[14] s) =
       (arithmeticStep schedulerPackedInsert)^[14] (packedView s)) ∧
  (∀ (s : ArithmeticState),
    packedView ((arithmeticStep scratchPackedDelete)^[28] s) =
       (arithmeticStep schedulerPackedDelete)^[28] (packedView s)) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 64 = 0) (one : s.nr 65 = 1)
    (outside : 3*(s.nm 0+1) < s.nr 94),
    readOutput ((arithmeticStep scratchPackedInsert)^[14] s) =
      readOutput s ++ [⟨s.nr 67,s.nr 72,s.nr 73,s.rr 64⟩]) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 64 = 0) (one : s.nr 65 = 1)
    (slot : ℕ) (pos : s.nm (s.nr 94) = slot+1) (inside : slot < s.nm 0)
    (outsideVictim : 3*s.nm 0 < s.nr 94) (outsideTail : 3*s.nm 0 < s.nr 96),
    let t := (arithmeticStep scratchPackedDelete)^[28] s
    (readOutput t).length = s.nm 0-1 ∧
      ∀ i < s.nm 0-1,
        (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]?) ∧
  (∀ (s : ArithmeticState) (delete : Bool) (j : ℕ) (h : j < 64),
    let code := if delete then scratchPackedDelete else scratchPackedInsert
    let t := (arithmeticStep code)^[if delete then 28 else 14] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j) ∧
  (∀ (s : ArithmeticState) (bank : Bool) (address : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep (recordChildStoreCode bank address))^[5] s
    t.pc = 5 ∧ t.halted = false ∧ t.nr 40 = s.nr 40+2*s.nr 41 ∧
      t.nm = Function.update (Function.update s.nm (s.nr 40) (s.nr (64+address)))
        (s.nr 40+s.nr 41) (if bank then 1 else 0) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧ (∀ j, j ≠ 40 → j ≠ 42 → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState) (pc i : ℕ) {edge : Edge}
    (h : (readOutput (activeChildState s pc))[i]? = some edge),
    s.nm (physicalChildCell s (3*i+1)) = edge.id ∧
      s.nm (physicalChildCell s (3*i+2)) = edge.u ∧
      s.nm (physicalChildCell s (3*i+3)) = edge.v ∧
      s.rm (physicalChildCell s i) = edge.weight) ∧
  (∀ (s : ArithmeticState) (i k : ℕ),
    physicalChildCell s (i+k) = physicalChildCell s i + k*(2*2^s.nr 2)) ∧
  (∀ (s : ArithmeticState) (pc row : ℕ) (hp : s.pc = 0)
    (hl : s.halted = false) (ncur : s.nr 10 = physicalChildCell s (3*row+1))
    (rcur : s.nr 11 = physicalChildCell s row) (stride : s.nr 12 = 2*2^s.nr 2)
    (inside : row < (readOutput (activeChildState s pc)).length),
    let t := (arithmeticStep readContextRowCode)^[8] s
    cachedRow t = (readOutput (activeChildState s pc))[row] ∧ t.pc = 8 ∧ t.halted = false ∧
      t.nr 10 = physicalChildCell s (3*(row+1)+1) ∧ t.nr 11 = physicalChildCell s (row+1) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ j, j < 10 ∨ 15 < j → t.nr j = s.nr j) ∧ (∀ j ≠ 13, t.rr j = s.rr j)) := by sorry

end AdaptiveRefresh.Main.Reduction

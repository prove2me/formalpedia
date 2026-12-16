-- Prove2me | Theorems.hex_d3.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_metadata_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_child_metadata_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T22:56:38.774206+00:00
-- url     : https://prove2.me/theorems/d312e604-122b-5c57-a1e6-6d6c2cb0e09c
-- title:
--   Correctness of the child input layout and metadata instructions
-- statement:
--   The allocation fits within the scheduler's reserved space. Metadata stores and loads preserve unrelated cells, and the quotient block computes the required row index within its work bound.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private allocationCells smallDivisor from Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_child_metadata_specifications :
  (∀ (edits : List PieceEdit),
    (edits.map allocationCells).sum ≤ 4*(edits.map pieceEditRecords).sum) ∧
  (∀ {m d stride firstRows laterRows : ℕ} (hm : 2 ≤ m)
    (power : m^(d+1) ≤ stride) (reported : firstRows+laterRows+1 ≤ m^d),
    18*stride + childInputCells m m + 4*(firstRows+laterRows) ≤ 32*stride) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let a := s.nr 58
    let L := s.nr 10
    let E := s.nr 11
    let t := (arithmeticStep allocateChildInputCode)^[20] s
    t.pc = 20 ∧ t.halted = false ∧ t.nr 17 = a ∧ t.nr 18 = a ∧
      t.nr 19 = a+(3+3*E) ∧ t.nr 20 = t.nr 19 ∧ t.nr 21 = 3+3*E ∧ t.nr 22 = 1+E ∧
      t.nr 23 = 0 ∧ t.nr 24 = 0 ∧ t.nr 58 = a+childInputCells L E ∧
      t.nm = Function.update (Function.update (Function.update s.nm a L) (a+1) (s.nr 14)) (a+2) E ∧
      t.rm = Function.update s.rm a (s.rr 14) ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58 → t.nr j = s.nr j)) ∧
  (∀ (store : Bool) (s : ArithmeticState) (hp : s.pc = 0)
    (hl : s.halted = false),
    let t := (arithmeticStep (metadataCode store))^[24] s
    t.pc = 24 ∧ t.halted = false ∧ t.rr = s.rr ∧ t.rm = s.rm ∧
      (∀ j : Fin 9, let r := childMetadataRegisters[j.val]'(by exact j.isLt)
        if store then t.nm (metadataHead s+j.val) = s.nr r else t.nr r = s.nm (metadataHead s+j.val)) ∧
      (∀ i, i < metadataHead s ∨ metadataHead s+9 ≤ i → t.nm i = s.nm i) ∧
      (∀ r, r ≠ 8 → r ≠ 9 → (store = false → r ∉ childMetadataRegisters) → t.nr r = s.nr r) ∧
      (store = false → t.nm = s.nm)) ∧
  (∀ (three : Bool),
    (schedulerQuotientCode three).length = 14) ∧
  (∀ (d x k : ℕ) (hd : 0 < d),
    let prefix' := x/(d*2^(k+1))
    let trial := 2*prefix'+1
    (if d*trial*2^k ≤ x then trial else 2*prefix') = x/(d*2^k)) ∧
  (∀ (three : Bool) (s : ArithmeticState) (bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (left : s.nr 32 = bits) (hz : s.nr 8 = 0)
    (ho : s.nr 9 = 1) (initial : s.nr 33 = s.nr 31/(smallDivisor three * 2^bits)),
    ∃ ticks ≤ 1+bits*(11+4*bits),
      let t := (arithmeticStep (schedulerQuotientCode three))^[ticks] s
      t.pc = 14 ∧ t.halted = false ∧ t.nr 33 = s.nr 31/smallDivisor three ∧
        t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
        (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j)) ∧
  (∀ (three : Bool) (s : ArithmeticState) (bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (left : s.nr 32 = bits) (hz : s.nr 8 = 0)
    (ho : s.nr 9 = 1) (zero : s.nr 33 = 0) (size : s.nr 31 < smallDivisor three * 2^bits),
    ∃ ticks ≤ 1+bits*(11+4*bits),
      let t := (arithmeticStep (schedulerQuotientCode three))^[ticks] s
      t.pc = 14 ∧ t.halted = false ∧ t.nr 33 = s.nr 31/smallDivisor three ∧
        t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
        (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j)) ∧
  (∀ (three : Bool) {bits height word : ℕ}
    (fits : height ≤ 2^bits) (kept : word ≤ 6*height),
    word < smallDivisor three * 2^(bits+4)) := by sorry

end AdaptiveRefresh.Main.Reduction

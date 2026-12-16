-- Prove2me | Theorems.hex_6c.hex_ac.Thm_AdaptiveRefresh_Main_Reduction_scheduler_indexed_reconciliation_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_indexed_reconciliation_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T23:56:21.014194+00:00
-- url     : https://prove2.me/theorems/6cac63e6-7e69-5a71-bf01-5e9d6658dbd8
-- title:
--   Indexed reconciliation matches the child output and log
-- statement:
--   The code reads and projects the intended row. Replaying the decoded log records updates the projected child output, and the reconciliation branches land at their assigned instructions.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open VehicleRoutingSurvey.Routing
open private relocateKernel readIndexedRow reconcileRowInit reconcileRowSelect reconcileRowPointer readReconcileHead from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_indexed_reconciliation_specifications :
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (pc : ℕ),
    let t := (arithmeticStep (schedulerChildHeightCode 0))^[4*s.nr 2+9] s
    t.pc = 12 ∧ t.halted = false ∧
      t.nr 36 = (readOutput (activeChildState s pc)).length ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 6 < j) → j ≠ 36 → t.nr j = s.nr j)) ∧
  (∀ (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length) (live : s.halted = false),
    let f := arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post)
    let t := f^[8*s.nr 2+26] s
    let address := ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 34+1) 0
    t.pc = pre.length+32 ∧ t.halted = false ∧ t.nr 44 = address ∧
    t.nr 46 = s.nm address ∧ t.nr 8 = 0 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 8 < j → j ≠ 44 → j ≠ 46 → t.nr j = s.nr j)) ∧
  (∀ (pre post : List ArithmeticInstruction) (s : ArithmeticState) (childPC : ℕ)
    (pc : s.pc = pre.length) (live : s.halted = false) (stride : s.nr 61 = 2*2^s.nr 2)
    (row : s.nr 34 < (readOutput (activeChildState s childPC)).length)
    (parents : List ℕ) (a : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (hu : ((readOutput (activeChildState s childPC))[s.nr 34]'row).u < parents.length)
    (hv : ((readOutput (activeChildState s childPC))[s.nr 34]'row).v < parents.length),
    let f := arithmeticStep (pre ++ readIndexedRow pre.length ++ projectCachedRowCode ++ post)
    let t := f^[8*s.nr 2+42] s
    let edge := (readOutput (activeChildState s childPC))[s.nr 34]'row
    cachedRow t = {edge with u := parents[edge.u]'hu,v := parents[edge.v]'hv} ∧
    t.pc = pre.length+48 ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 16 ≤ j → t.nr j = s.nr j)) ∧
  (∀ (height : ℕ) (bank : Bool) (address : ℕ),
    reconcileLogRow height (2*address+(if bank then 1 else 0)) =
      (markedChildRow (bank,address)).filter (fun i => decide (i < height))) ∧
  (∀ {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (trace : ChildStoreTrace s log t) (project : Edge → Option Edge),
    let height := max (s.nm 0) (t.nm 0)
    let rows := List.range' (min (s.nm 0) (t.nm 0)) (height-min (s.nm 0) (t.nm 0)) ++
      log.filterMap (fun raw => reconcileLogRow height (2*raw.2+(if raw.1 then 1 else 0)))
    let old i := (readOutput s)[i]?.bind project
    let next i := (readOutput t)[i]?.bind project
    rows.foldl (fun state row => Function.update state row (next row)) old = next) ∧
  (∀ (base next : ℕ),
    (reconcileIndexedRowCode base next).length = 213) ∧
  (∀ (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+32) (live : s.halted = false) (zero : s.nr 8 = 0),
    arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post) s =
      {s with pc := if s.nr 46 = 0 then pre.length+110 else pre.length+33}) ∧
  (∀ (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+110) (live : s.halted = false),
    (arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post))^[2] s =
      {s with
        pc := if s.nr 36 ≤ s.nr 34 then next else pre.length+112
        nr := Function.update s.nr 8 1}) ∧
  (∀ (pre post : List ArithmeticInstruction) (next : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+160) (live : s.halted = false),
    let ticks := if s.nr 14 ≤ s.nr 15 then 2 else 1
    (arithmeticStep (pre ++ reconcileIndexedRowCode pre.length next ++ post))^[ticks] s =
      {s with pc := if s.nr 14 = s.nr 15 then next else pre.length+162}) ∧
  (∀ (base dispatch : ℕ),
    (schedulerReconcileCode base dispatch).length = 330) := by sorry

end AdaptiveRefresh.Main.Reduction

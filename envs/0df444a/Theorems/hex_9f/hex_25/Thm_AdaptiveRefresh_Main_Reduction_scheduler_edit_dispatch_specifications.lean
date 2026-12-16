-- Prove2me | Theorems.hex_9f.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_edit_dispatch_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_edit_dispatch_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T07:41:17.448641+00:00
-- url     : https://prove2.me/theorems/9f25f860-28c4-518d-9f77-4858b2fd0a89
-- title:
--   Correctness of the scheduler's edit cursor and dispatch
-- statement:
--   The dispatcher reads the decoded edit, advances the cursor by the corresponding payload, and selects the proper handler. The deletion instruction block preserves the child's input arrays.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_edit_dispatch_specifications :
  (∀ (s : ArithmeticState) (pc i : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (cursor : s.nr 28 = physicalChildCell s (3*i+1)) (step : s.nr 12 = 2*2^s.nr 2)
    {e : Edge} (row : (readOutput (activeChildState s pc))[i]? = some e)
    (tag : e.id ≤ 2)
    (birth : e.id = 2 → ∃ dims, (readOutput (activeChildState s pc))[i+1]? = some dims),
    let t := (arithmeticStep contextEditHeaderCode)^[if e.id = 2 then 14 else 8] s
    t.pc = 14 ∧ t.halted = false ∧ t.nr 13 = e.id ∧ t.nr 27 = e.u ∧ t.nr 15 = e.v ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 60 = s.nr 60 ∧
      (e.id < 2 → t.nr 28 = physicalChildCell s (3*(i+1)+1)) ∧
      (∀ dims, (readOutput (activeChildState s pc))[i+1]? = some dims → e.id = 2 →
        t.nr 10 = dims.id ∧ t.nr 11 = dims.u ∧ t.nr 28 = physicalChildCell s (3*(i+2)+1))) ∧
  (∀ (s : ArithmeticState) (pc : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false),
    let ticks := 4*s.nr 2+6
    let t := (arithmeticStep contextFrameStartCode)^[2*ticks+8] s
    t.pc = 26 ∧ t.halted = false ∧ t.nr 60 = (readOutput (activeChildState s pc)).length ∧
      t.nr 28 = physicalChildCell s 1 ∧ t.nr 12 = 2*2^s.nr 2 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.nr j = s.nr j)) ∧
  (∀ (base finish remove erase birth : ℕ)
    (s : ArithmeticState) (ticks j : ℕ) (safe : j ∉ ([8,10,11,13,15,27,28,60] : List ℕ)),
    let t := (arithmeticStep (List.replicate base .halt ++ schedulerEditDispatchCode base finish remove erase birth))^[ticks] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j) ∧
  (∀ (pre post : List ArithmeticInstruction)
    (finish remove erase birth : ℕ) (s : ArithmeticState)
    (hp : s.pc = pre.length) (hl : s.halted = false) (empty : s.nr 60 = 0),
    let P := pre ++ schedulerEditDispatchCode pre.length finish remove erase birth ++ post
    (arithmeticStep P)^[2] s = {s with pc := finish,nr := Function.update s.nr 8 0}) ∧
  (∀ (pre post : List ArithmeticInstruction)
    (finish remove erase birth : ℕ) (s : ArithmeticState) (pc i : ℕ)
    (hp : s.pc = pre.length) (hl : s.halted = false) (more : 0 < s.nr 60)
    (cursor : s.nr 28 = physicalChildCell s (3*i+1)) (step : s.nr 12 = 2*2^s.nr 2)
    {e : Edge} (row : (readOutput (activeChildState s pc))[i]? = some e)
    (tag : e.id ≤ 2)
    (hasBirth : e.id = 2 → ∃ dims, (readOutput (activeChildState s pc))[i+1]? = some dims),
    let P := pre ++ schedulerEditDispatchCode pre.length finish remove erase birth ++ post
    let ticks := 2 + (if e.id = 2 then 14 else 8) + (if e.id = 0 then 4 else if e.id = 1 then 6 else 10)
    let t := (arithmeticStep P)^[ticks] s
    t.pc = (if e.id = 0 then remove else if e.id = 1 then erase else birth) ∧ t.halted = false ∧
      t.nr 27 = e.u ∧ t.nr 15 = e.v ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      (e.id < 2 → t.nr 60 = s.nr 60-1 ∧ t.nr 28 = physicalChildCell s (3*(i+1)+1)) ∧
      (∀ dims, (readOutput (activeChildState s pc))[i+1]? = some dims → e.id = 2 →
        t.nr 10 = dims.id ∧ t.nr 11 = dims.u ∧ t.nr 60 = s.nr 60-2-dims.id-dims.u ∧
        t.nr 28 = physicalChildCell s (3*(i+2)+1))) ∧
  (∀ {fuel : ℕ} {rows : Graph} {edit : PieceEdit} {rest : List PieceEdit}
    (decodes : decodeEdits (fuel+1) rows = some (edit::rest)),
    ∃ tag suffix : Graph,
      rows = tag ++ suffix ∧ decodeEdits fuel suffix = some rest ∧
      match edit with
      | .remove key => ∃ row, tag = [row] ∧ row.id = 0 ∧ row.u = key
      | .eraseEdge key edgeId => ∃ row, tag = [row] ∧ row.id = 1 ∧ row.u = key ∧ row.v = edgeId
      | .create key parents edges =>
          ∃ row dims payload,
            tag = row::dims::payload ∧ row.id = 2 ∧ row.u = key ∧
              payload.length = dims.id+dims.u ∧ parents = (payload.take dims.id).map Edge.id ∧
              edges = ((payload.drop dims.id).take dims.u).map (fun e => {e with weight := 1})) ∧
  (∀ {fuel i : ℕ} {rows : Graph} {edit : PieceEdit}
    {rest : List PieceEdit} (decodes : decodeEdits (fuel+1) (rows.drop i) = some (edit::rest)),
    decodeEdits fuel (rows.drop (i+pieceEditRecords edit)) = some rest ∧
      match edit with
      | .remove key => ∃ row, rows[i]? = some row ∧ row.id = 0 ∧ row.u = key
      | .eraseEdge key edgeId => ∃ row, rows[i]? = some row ∧ row.id = 1 ∧
          row.u = key ∧ row.v = edgeId
      | .create key parents edges => ∃ row dims,
          rows[i]? = some row ∧ rows[i+1]? = some dims ∧ row.id = 2 ∧ row.u = key ∧
          dims.id = parents.length ∧ dims.u = edges.length) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (separate : s.nr 17 + s.nr 21 ≤ s.nr 19) (room : s.nr 19+2 ≤ s.nr 56),
    let t := (arithmeticStep childDeletionCode)^[6] s
    ChildInputArrays t n m η G ([1,s.nr 15],[]) ∧ t.pc = 6 ∧ t.halted = false ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i, i < s.nr 19 ∨ s.nr 19+2 ≤ i → t.nm i = s.nm i) ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 23 → j ≠ 24 → t.nr j = s.nr j)) := by sorry

end AdaptiveRefresh.Main.Reduction

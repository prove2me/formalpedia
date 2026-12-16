-- Prove2me | Theorems.hex_b4.hex_2a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_prepass_execution_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_prepass_execution_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T10:50:44.33436+00:00
-- url     : https://prove2.me/theorems/b42a6513-2a4d-5ca7-ae03-64e04d442b2f
-- title:
--   The online prepass reads and advances the exact decomposition frame
-- statement:
--   Track the remaining edit records, the cursor, the removal marks, and the restart of replay.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_74.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerPrepassExecution

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private rememberRemaining from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private markRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable

theorem scheduler_prepass_execution_specifications :
  (∀ {s u t : InteractionState} {a b : ℕ}
    (first : u = {s with machine := u.machine,work := s.work+a})
    (second : t = {u with machine := t.machine,work := u.work+b}),
    t = {s with machine := t.machine,work := s.work+(b+a)}) ∧
  (∀ (pre post : OnlineProgram)
    (finish remove erase birth n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (pc : s.machine.pc = pre.length) (live : s.machine.halted = false)
    (running : s.done = false) (empty : s.machine.nr 60 = 0),
    let code := rememberRemaining ++ schedulerEditDispatchCode (pre.length+2) finish remove erase birth
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let regs := Function.update (Function.update s.machine.nr 8 0) 50 0
    let machine := {s.machine with pc := finish, nr := regs}
    (onlineStep P n m 0 T ε G false S ω)^[4] s = {s with machine := machine,work := s.work+4}) ∧
  (∀ (P pre post : OnlineProgram) (finish remove erase birth childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (rememberRemaining ++ schedulerEditDispatchCode (pre.length+2) finish remove erase birth).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) {kind : ℕ}
    (tagEq : e.id = kind) (tag : kind ≤ 2)
    (hasBirth : kind = 2 → ∃ dims, (readOutput (activeChildState s.machine childPC))[i+1]? = some dims),
    let ticks := (2+(if kind = 2 then 14 else 8)+(if kind = 0 then 4 else if kind = 1 then 6 else 10))+2
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = (if kind = 0 then remove else if kind = 1 then erase else birth) ∧
    t.machine.nr 50 = s.machine.nr 60 ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (kind < 2 → t.machine.nr 60 = s.machine.nr 60-1 ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)) ∧
    (∀ dims, (readOutput (activeChildState s.machine childPC))[i+1]? = some dims → kind = 2 →
      t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
      t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)) ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 0),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*s.machine.nr 2+52
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if s.machine.nm (pieceContextAddress s.machine e.u) = 0 then pre.length else retire) ∧
    t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = Function.update s.machine.nm address (s.machine.nr 60) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 12 = s.machine.nr 12 ∧
    t.machine.nr 56 = s.machine.nr 56 ∧ t.machine.nr 27 = e.u ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 0)
    (absent : s.machine.nm (pieceContextAddress s.machine e.u) = 0),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*s.machine.nr 2+52
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length ∧ t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = Function.update s.machine.nm address (s.machine.nr 60) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 12 = s.machine.nr 12 ∧
    t.machine.nr 56 = s.machine.nr 56) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 1),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let t := (onlineStep P n m 0 T ε G false S ω)^[18] s
    t = {s with machine := t.machine,work := s.work+18} ∧ t.machine.pc = pre.length ∧
    t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre skipBirthPayloadCode (.core (.jump again) :: post))
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
    t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nr 60 = s.machine.nr 60 ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e dims : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 2)
    (dimensions : (readOutput (activeChildState s.machine childPC))[i+1]? = some dims),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 4*s.machine.nr 2+41
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧ t.machine.halted = false ∧
    t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)+(dims.id+dims.u)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 12 = s.machine.nr 12 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (replay childPC n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let code := contextFrameStartCode.map (relocateBranch pre.length) ++ [ArithmeticInstruction.jump replay]
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let ticks := 8*s.machine.nr 2+21
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = replay ∧ t.machine.halted = false ∧
    t.machine.nr 60 = (readOutput (activeChildState s.machine childPC)).length ∧
    t.machine.nr 28 = physicalChildCell s.machine 1 ∧ t.machine.nr 12 = 2*2^s.machine.nr 2 ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (entry childPC bits root floor : ℕ) (rows : Graph)
    (edits : List PieceEdit) (s : InteractionState) (empty : SchedulerEmptyLedger s.machine)
    (pc : s.machine.pc = entry) (live : s.machine.halted = false) (running : s.done = false)
    (buffer : readOutput (activeChildState s.machine childPC) = rows)
    (slot : s.machine.nr 1 = root) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (stride : s.machine.nr 12 = 2*2^bits) (count : s.machine.nr 60 = rows.length)
    (cursor : s.machine.nr 28 = physicalChildCell s.machine 1)
    (decoded : decodeEdits rows.length rows = some edits),
    SchedulerFirstScan entry childPC bits root floor rows ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s) ∧
  (∀ {entry childPC bits root floor : ℕ} {rows : Graph}
    {edit : PieceEdit} {rest : List PieceEdit} {s t : InteractionState}
    (atHeader : SchedulerFrameCursor entry childPC bits root floor rows (edit::rest) s)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (buffer : readOutput (activeChildState t.machine childPC) = rows)
    (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
    (offset : t.machine.nr 56 = s.machine.nr 56) (stride : t.machine.nr 12 = s.machine.nr 12)
    (count : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1)),
    SchedulerFrameCursor entry childPC bits root floor rows rest t) := by sorry

end AdaptiveRefresh.Main.Reduction

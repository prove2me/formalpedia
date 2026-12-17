-- Prove2me | Theorems.hex_d4.hex_93.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_initial_prefix_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_dense_initial_prefix_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-17T00:54:11.674886+00:00
-- url     : https://prove2.me/theorems/d49349b8-68de-5b66-a523-4e0eb6aec383
-- title:
--   Certified first report normalization
-- statement:
--   The installed scheduler preserves the certified initial source and sampler state through first report normalization.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private registerStorePrelude from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private frameAddressSetup from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private frameStrideSetup from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private frameCursorFinish from Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private metadataTransfers from Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_dense_initial_prefix_specifications :
  (∀ {buffer s t : ArithmeticState}
    (floor : t.nr 56 = s.nr 56) (metadata : t.nr 57 = s.nr 57)
    (unchanged : ∀ i,
      (metadataHead (atContext s 1) ≤ i ∧ i < metadataHead (atContext s 1)+9) ∨
        (∃ j, 17 ≤ j ∧ j ≤ 20 ∧ buffer.nr j ≤ i ∧ i < buffer.nr j+buffer.nr (j+4)) →
      t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinRootBufferFrame buffer s t) ∧
  (∀ {P : OnlineProgram} {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {ω : BucketTape} {q : InteractionState}
    (scope : ∀ i < ticks,
      ∃ op : ArithmeticInstruction,
        P[((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc]? = some (.core op) ∧
        destination (.core op) ≠ some (false,1)),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.nr 1 = q.machine.nr 1) ∧
  (∀ {P : OnlineProgram} {base n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {ω : BucketTape} {s : InteractionState}
    (scope : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      ∃ op : ArithmeticInstruction, P[q.machine.pc]? = some (.core op) ∧ base ≤ q.machine.pc ∧
        SchedulerTargetsAtLeast (base+1) (.core op))
    (running : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).done = false)
    (live : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.halted = false),
    ∀ i, 0 < i → i ≤ ticks → base < ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc) ∧
  (∀ (base dispatch : ℕ) (regs : List (Bool × ℕ)),
    ∀ inst ∈ schedulerDecompositionCallback base dispatch regs, ∃ op : ArithmeticInstruction,
      inst = .core op ∧ destination (.core op) ≠ some (false,1)) ∧
  (∀ {P pre post : OnlineProgram} {targets : List ℕ} {n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre++(resumeDispatchCode pre.length targets).map OnlineInstruction.core++post)
    (inside : ∀ i < ticks,
      let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc
      pre.length ≤ pc ∧ pc < pre.length+(resumeDispatchCode pre.length targets).length),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.nr 1 = s.machine.nr 1) ∧
  (∀ (P callbackPre callbackPost gatePre gatePost normalizePre normalizePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (replay childPC bits floor slots n m T : ℕ)
    (ε : ℝ) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (edits : List PieceEdit) (final : List ExpanderPiece)
    (callback : P = callbackPre++schedulerDecompositionCallback callbackPre.length gatePre.length regs++callbackPost)
    (gate : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalizePre.length replay)]++gatePost)
    (normalizer : P = normalizePre++(schedulerInitialReportCode normalizePre.length replay).map .core++normalizePost)
    (pc : s.machine.pc = callbackPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (metadata : metadataHead s.machine+9 ≤ floor)
    (metadataPositive : 0 < metadataHead s.machine)
    (empty : SchedulerEmptyLedger s.machine)
    (rowsAt : readOutput (activeChildState s.machine childPC) = rows)
    (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits [] edits = some final) (space : rows.length+4 ≤ 2^bits)
    (firstTag : s.machine.nr 63 = 0),
    let step := bernsteinRoutedStep slots P n m T ε G S
    ∃ callbackTicks normalizeTicks,
      callbackTicks = regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3 ∧
      normalizeTicks ≤ 4*bits+24+7*(3*rows.length+1)+((8*bits+54)*edits.length+2)+
        7+((edits.map fun e => (8*bits+60)*pieceEditRecords e).sum+2)+7 ∧
      let origin := (step^[callbackTicks+2] (s,tapes)).1
      let t := step^[normalizeTicks+(callbackTicks+2)] (s,tapes)
      StoredChild regs (atContext origin.machine 1) (activeChildState s.machine childPC) ∧
      SchedulerInitialReplayInput replay childPC bits floor (edits.foldl advancePieceBatches []) t.1 ∧
      SchedulerSavedInitialReport origin.machine t.1.machine ∧
      t.1 = {s with machine := t.1.machine,work := s.work+(normalizeTicks+(callbackTicks+2))} ∧
      t.2 = tapes ∧ t.1.machine.nr 63 = 1 ∧
      (∀ ctx < 2^bits-2-rows.length, 2 ≤ ctx → ∀ j,
        contextBankView t.1.machine.nm floor bits ctx j = 0 ∧
        contextBankView t.1.machine.rm floor bits ctx j = 0) ∧
      (∀ i < floor, t.1.machine.nm i = origin.machine.nm i ∧ t.1.machine.rm i = origin.machine.rm i) ∧
      origin.machine.nr 56 = s.machine.nr 56 ∧ origin.machine.nr 57 = s.machine.nr 57 ∧
      (∀ j : Fin 9, origin.machine.nm (metadataHead (atContext origin.machine 1)+j.val) =
        s.machine.nr (childMetadataRegisters[j.val]'(j.isLt.trans_le (by decide : 9 ≤ childMetadataRegisters.length)))) ∧
      (∀ i < s.machine.nr 56, metadataHead (atContext origin.machine 1)+9 ≤ i →
        origin.machine.nm i = s.machine.nm i ∧ origin.machine.rm i = s.machine.rm i) ∧
      origin.machine.nm (contextAddress bits 1 (floor+childDataCell 0)) = rows.length ∧
      (∀ r ∈ ([38,41,57,58] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧
      t.1.machine.nr 61 = 2*2^bits ∧
      (∀ i < normalizeTicks, let v := (step^[i+(callbackTicks+2)] (s,tapes)).1
        normalizePre.length ≤ v.machine.pc ∧
        v.machine.pc < normalizePre.length+(schedulerInitialReportCode normalizePre.length replay).length) ∧
      t.1.machine.rm (t.1.machine.nr 57) = s.machine.rm (s.machine.nr 57) ∧
      (∀ forbidden,
        (forbidden < callbackPre.length ∨
          callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length ≤ forbidden) →
        (forbidden < gatePre.length ∨ gatePre.length+2 ≤ forbidden) →
        ∀ i < callbackTicks+2, let v := (step^[i] (s,tapes)).1
        v.machine.pc ≠ forbidden ∧ v ∉ schedulerDrawStates P ∧ v.machine.nr 1 = s.machine.nr 1 ∧
        (callbackPre.length < gatePre.length → callbackPre.length < normalizePre.length →
          callbackPre.length < replay → 0 < i → callbackPre.length < v.machine.pc)) ∧
      t.1.machine.rr 62 = s.machine.rr 62) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {entry childPC bits floor slots limit strength maxBirth rawRows : ℕ}
    {η : ℝ} {B : ResourceBounds} {regs : List (Bool × ℕ)} {pieces : List PieceBatch}
    {s : InteractionState} {origin : ArithmeticState} {tapes : Fin (slots+1) → BucketTape}
    (ready : SchedulerInitialReplayInput entry childPC bits floor pieces s)
    (saved : SchedulerSavedInitialReport origin s.machine)
    (space : 2 ≤ limit) (reserved : limit ≤ 2^bits-2-rawRows)
    (empty : ∀ ctx < 2^bits-2-rawRows, 2 ≤ ctx → ∀ i,
      contextBankView s.machine.nm floor bits ctx i = 0 ∧ contextBankView s.machine.rm floor bits ctx i = 0),
    let rows := readOutput (activeChildState s.machine childPC)
    let edits := initialSamplerEdits pieces
    ∃ scan : SchedulerPassInvariant regs entry childPC bits 1 floor rows
        ⟨frameRecordCount edits,fun _ => 0,[]⟩ edits s,
      BernsteinReplayMemory true limit origin s.machine ∧
      BernsteinSamplerArchive strength maxBirth slots B η scan.pieces tapes authority) ∧
  (∀ (pieces : List PieceBatch)
    (unique : (pieces.map fun b => b.start.key).Nodup),
    applyPieceEdits [] (initialSamplerEdits pieces) =
      some (((initialSamplerEdits pieces).foldl advancePieceBatches []).map PieceBatch.checkpoint)) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    frameRecordCount (initialSamplerEdits (edits.foldl advancePieceBatches batches)) ≤
      frameRecordCount (initialSamplerEdits batches)+frameRecordCount edits) ∧
  (∀ {regs : List (Bool × ℕ)}
    {entry childPC bits floor limit maxBirth strength slots : ℕ} {rows : Graph} {scan : FrameScanState}
    {edits : List PieceEdit} {q : InteractionState} {first : Bool} {origin : ArithmeticState}
    {B : ResourceBounds} {η : ℝ} {unread : Fin (slots+1) → BucketTape}
    (ready : SchedulerPassInvariant regs entry childPC bits 1 floor rows scan edits q)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory first limit origin q.machine)
    (offset : floor = 32*2^bits) (metadata : q.machine.nr 57 = 8*2^bits)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits),
    3*q.machine.nm 0 < floor ∧
    (∀ j < 2^bits, 3*q.machine.nm 0 < q.machine.nr 57+9*j ∧ q.machine.nr 57+9*j+9 ≤ floor) ∧
    (∀ b ∈ scan.batches, metadataHead (atContext q.machine (ready.pieces.slot b.start.key))+9 ≤ floor)) ∧
  (∀ {base seen later : ℕ} {s t : ArithmeticState}
    (frame : SchedulerAdministrativeFrame s t) (bound : s.nr 58 ≤ base+4*seen) (consumed : seen ≤ later),
    t.nr 58 ≤ base+4*later) ∧
  (∀ {base seen lower upper slot key : ℕ} {parents : List ℕ} {edges : Graph} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper slot s t (childInputCells parents.length edges.length))
    (bound : s.nr 58 ≤ base+4*seen),
    t.nr 58 ≤ base+4*(seen+pieceEditRecords (.create key parents edges))) ∧
  (∀ {base seen lower upper slot key id : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper slot s t)
    (bound : s.nr 58 ≤ base+4*seen),
    t.nr 58 ≤ base+4*(seen+pieceEditRecords (.eraseEdge key id))) := by sorry

end AdaptiveRefresh.Main.Reduction

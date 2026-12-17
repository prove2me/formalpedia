-- Prove2me | Theorems.hex_c6.hex_fc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_replay_entry_specifications_part
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_replay_entry_specifications_part
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-17T01:13:56.403902+00:00
-- url     : https://prove2.me/theorems/c6fcd0d8-5734-5316-b21c-8a0b921c5a53
-- title:
--   The scheduler prepares its first report and preserves certified state through replay
-- statement:
--   The installed scheduler parks its root and normalizes the first certified decomposition. Both replay passes preserve the archive, saved input region, and stated work bounds.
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

theorem scheduler_initial_replay_entry_specifications_part :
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
    t.nr 58 ≤ base+4*(seen+pieceEditRecords (.eraseEdge key id))) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (gate erase birth childPC bits floor slots limit n m T strength maxBirth activationRate : ℕ) (regs : List (Bool × ℕ))
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edits : List PieceEdit) (batches : List PieceBatch) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (first : Bool) (origin : ArithmeticState)
    (scanBlock : P = scanPre++(schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core++scanPost)
    (retireBlock : P = retirePre++schedulerRetireCode retirePre.length scanPre.length++retirePost)
    (replayBlock : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birth).map .core++replayPost)
    (coordinator : ℕ) (scanAbove : coordinator ≤ scanPre.length)
    (retireAbove : coordinator ≤ retirePre.length) (replayAbove : coordinator ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length gate erase birth).length)
    (rootFits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (valid : applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint))
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces tapes authority)
    (memory : BernsteinReplayMemory first limit origin s.machine)
    (allocationBudget : s.machine.nr 59+edits.countP PieceEdit.creates ≤ limit)
    (Keep : InteractionState → (Fin (slots+1) → BucketTape) → Prop)
    (keepInitially : Keep s tapes)
    (keepAdmin : ∀ q unread ticks, Keep q unread → 3*q.machine.nm 0 < 8*2^bits →
      let r := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      r.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine r.machine →
      (∀ i < ticks, coordinator ≤ ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc) → Keep r unread)
    (Observe : ∀ (q : InteractionState) {children : List PieceBatch},
      SchedulerLiveLedger regs children q.machine → (Fin (slots+1) → BucketTape) → Prop)
    (observeInitially : Observe s ready.pieces tapes)
    (observeAdmin : ∀ q unread ticks {before after : List PieceBatch}
      (old : SchedulerLiveLedger regs before q.machine),
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerLiveLedger regs after t.machine,
      Observe q old unread → 3*q.machine.nm 0 < 8*2^bits →
      q.machine.nr 2 = bits → q.machine.nr 56 = floor → q.machine.nr 57 = 8*2^bits →
      t.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine t.machine →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      Observe t next unread)
    (Account : ∀ (records work : ℕ) {pieces : List PieceBatch} {q : ArithmeticState},
      SchedulerLiveLedger regs pieces q → Prop)
    (accountInitially : Account 0 0 ready.pieces)
    (accountAdmin : ∀ records work available {before after : List PieceBatch} {q r : ArithmeticState}
      (old : SchedulerLiveLedger regs before q) (next : SchedulerLiveLedger regs after r),
      records ≤ available → SchedulerAdministrativeFrame q r →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
        next.paused b.start.key = old.paused b.start.key) →
      Account records work old → Account available work next)
    (arenaFloor : floor = 32*2^bits) (packedBound : 3*(limit*maxBirth+1) < 8*2^bits)
    (arenaRegisters : ∀ q unread, Keep q unread → q.machine.nr 57 = 8*2^bits ∧ q.machine.nr 41 = 8*2^bits)
    (activate : ∀ scan edit rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      edit ∈ edits →
      BernsteinReplayEdits scan (edit::rest) (edits.foldl advancePieceBatches batches) →
      BernsteinSamplerArchive strength maxBirth slots B η state.pieces unread authority →
      BernsteinReplayMemory first limit origin q.machine →
      Keep q unread →
      Observe q state.pieces unread →
      q.machine.nr 59+(edit::rest).countP PieceEdit.creates ≤ limit →
      (match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest) →
      ∀ records spent, records+pieceEditRecords edit ≤ frameRecordCount edits → Account records spent state.pieces →
      ∃ ticks, let advanced := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
        ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
            (advanceFrameReplay scan edit) rest advanced.1,
          BernsteinSamplerArchive strength maxBirth slots B η next.pieces advanced.2 authority ∧
          BernsteinReplayMemory first limit origin advanced.1.machine ∧
          advanced.1.outputs = q.outputs ∧ advanced.1.G = q.G ∧ advanced.1.work = q.work+ticks ∧
          advanced.1.machine.nr 59 = q.machine.nr 59+(if edit.creates then 1 else 0) ∧
          (first = true → ticks ≤ activationRate*pieceEditRecords edit) ∧ Keep advanced.1 advanced.2 ∧
          Account (records+pieceEditRecords edit) (spent+ticks) next.pieces ∧
          Observe advanced.1 next.pieces advanced.2),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      ∃ finished : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          ⟨0,fun _ => 0,edits.foldl advancePieceBatches batches⟩ [] t.1,
        BernsteinSamplerArchive strength maxBirth slots B η finished.pieces t.2 authority ∧
        BernsteinReplayMemory first limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
        t.1.machine.nr 59 ≤ s.machine.nr 59+edits.countP PieceEdit.creates ∧
        Keep t.1 t.2 ∧
        ∃ administrative active, t.1.work = s.work+administrative+active ∧
          administrative ≤ (28*bits+158)*edits.length+(8*bits+75)*ready.pieces.retirementRows edits+(8*bits+25) ∧
          (first = true → active ≤ activationRate*frameRecordCount edits) ∧
          Account (frameRecordCount edits) active finished.pieces ∧ Observe t.1 finished.pieces t.2) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P callbackPre callbackPost gatePre gatePost normalizePre normalizePost : OnlineProgram)
    (regs : List (Bool × ℕ)) (prepass childPC bits floor slots limit n m T strength maxBirth : ℕ)
    (ε C φ η : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (frame : Snapshot) (later : List Snapshot)
    (callback : P = callbackPre++schedulerDecompositionCallback callbackPre.length gatePre.length regs++callbackPost)
    (gate : P = gatePre++[.core (.natConst 8 0),.core (.natBranch 63 8 normalizePre.length prepass)]++gatePost)
    (normalizer : P = normalizePre++(schedulerInitialReportCode normalizePre.length prepass).map .core++normalizePost)
    (pc : s.machine.pc = callbackPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (slot : s.machine.nr 1 = 1) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (metadata : metadataHead s.machine+9 ≤ floor) (metadataPositive : 0 < metadataHead s.machine)
    (empty : SchedulerEmptyLedger s.machine)
    (visible : readOutput (activeChildState s.machine childPC) = frame.H)
    (source : ValidDecompositionTrace C φ n m [] (frame::later))
    (space : frame.H.length+4 ≤ 2^bits) (limitPos : 2 ≤ limit)
    (reserved : limit ≤ 2^bits-2-frame.H.length)
    (firstTag : s.machine.nr 63 = 0),
    ∃ callbackTicks normalizeTicks pieces,
      callbackTicks = regs.length*(4*bits+11)+24+(2*(4*bits+6)+8)+3 ∧
      normalizeTicks ≤ 4*bits+24+7*(3*frame.H.length+1)+((8*bits+54)*frame.H.length+2)+
        7+((8*bits+60)*frame.H.length+2)+7 ∧
      let step := bernsteinRoutedStep slots P n m T ε G S
      let origin := (step^[callbackTicks+2] (s,tapes)).1
      let t := step^[normalizeTicks+(callbackTicks+2)] (s,tapes)
      let report := readOutput (activeChildState t.1.machine childPC)
      let edits := initialSamplerEdits pieces
      let samplers := edits.foldl advancePieceBatches []
      let original := pieces.map PieceBatch.checkpoint
      ∃ ready : SchedulerPassInvariant regs prepass childPC bits 1 floor report
          ⟨frameRecordCount edits,fun _ => 0,[]⟩ edits t.1,
        StoredChild regs (atContext origin.machine 1) (activeChildState s.machine childPC) ∧
        BernsteinReplayMemory true limit origin.machine t.1.machine ∧
        BernsteinSamplerArchive strength maxBirth slots B η ready.pieces t.2 authority ∧
        decodeEdits report.length report = some edits ∧
        applyPieceEdits [] edits = some (samplers.map PieceBatch.checkpoint) ∧
        ValidDecomposition C φ n m frame.G original ∧ ValidDecompositionTrace C φ n m original later ∧
        List.Forall₂ SamplerMatchesPiece pieces samplers ∧ t.1.machine.nr 63 = 1 ∧
        t.1 = {s with machine := t.1.machine,work := s.work+(normalizeTicks+(callbackTicks+2))} ∧
        t.2 = tapes ∧ (∀ i < floor, t.1.machine.nm i = origin.machine.nm i ∧ t.1.machine.rm i = origin.machine.rm i) ∧
        origin.machine.nr 56 = s.machine.nr 56 ∧ origin.machine.nr 57 = s.machine.nr 57 ∧
        (∀ j : Fin 9, origin.machine.nm (metadataHead (atContext origin.machine 1)+j.val) =
          s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
        (∀ i < s.machine.nr 56, metadataHead (atContext origin.machine 1)+9 ≤ i →
          origin.machine.nm i = s.machine.nm i ∧ origin.machine.rm i = s.machine.rm i) ∧
        frameRecordCount edits ≤ frame.H.length ∧
        origin.machine.nm (contextAddress bits 1 (floor+childDataCell 0)) = frame.H.length ∧
        (∀ r ∈ ([38,41,57,58] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧
        t.1.machine.nr 61 = 2*2^bits ∧
        t.1.machine.nr 59 = 2 ∧
        (∀ i < normalizeTicks, let v := (step^[i+(callbackTicks+2)] (s,tapes)).1
          normalizePre.length ≤ v.machine.pc ∧
          v.machine.pc < normalizePre.length+(schedulerInitialReportCode normalizePre.length prepass).length) ∧
        t.1.machine.rm (t.1.machine.nr 57) = s.machine.rm (s.machine.nr 57) ∧
        (∀ forbidden,
          (forbidden < callbackPre.length ∨
            callbackPre.length+(schedulerDecompositionCallback callbackPre.length gatePre.length regs).length ≤ forbidden) →
          (forbidden < gatePre.length ∨ gatePre.length+2 ≤ forbidden) →
          ∀ i < callbackTicks+2, let v := (step^[i] (s,tapes)).1
          v.machine.pc ≠ forbidden ∧ v ∉ schedulerDrawStates P ∧ v.machine.nr 1 = s.machine.nr 1 ∧
          (callbackPre.length < gatePre.length → callbackPre.length < normalizePre.length →
            callbackPre.length < prepass → 0 < i → callbackPre.length < v.machine.pc)) ∧
      t.1.machine.rr 62 = s.machine.rr 62) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (C K samplingK d n m T slots limit strength maxBirth : ℕ)
    (decomposer : OnlineProgram) (ε η : ℝ) (B : ResourceBounds) (G : Graph)
    (S strategy : Strategy) (ω : BucketTape) (tapes : Fin (slots+1) → BucketTape)
    (rootSlot : 1 ≤ slots) (positive : 0 < n) (dense : n < m) (capacity : G.length ≤ m)
    (unit : UnweightedInput G) (limitPos : 2 ≤ limit)
    (configuredStrength : strength = samplingK*(capacityBits m)^2)
    (success : SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G strategy (tapes ⟨1,by omega⟩))
    (arena : ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^((d+1)*capacityBits m)),
    bernsteinInitialized_firstReplaySpec (authority := authority) C K samplingK d n m T slots limit strength maxBirth
      decomposer ε η B G S strategy ω tapes rootSlot positive dense capacity unit limitPos configuredStrength success arena) := by sorry

end AdaptiveRefresh.Main.Reduction

-- Prove2me | Theorems.hex_7a.hex_a9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_runs_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_installed_runs_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T18:06:30.793496+00:00
-- url     : https://prove2.me/theorems/7aa97351-bec7-599a-9c9c-994c881af704
-- title:
--   The installed scheduler runs native children to their checkpoints and starts the root
-- statement:
--   The register cover and native instruction simulation hold for the linked program. Initialization mounts the root and reaches its first decomposition callback within the stated work.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_48.hex_b7.Def_AdaptiveRefresh_Main_Reduction_SchedulerInstalledRunsBatch

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open private initialReportGates from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private initializedFront from Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
open private coreAt from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private registerLoadTail from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private scalePrefix from Definitions.hex_4b.hex_7f.Def_AdaptiveRefresh_Main_Reduction_SchedulerArena
open private blocks from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private contextAccessBlock from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private width from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private childBody from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private dataPrelude from Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
open private dataTail from Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private plainHooks from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private coreAt from Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_installed_runs_specifications :
  ((∀ {before after : ArithmeticState} {j : ℕ}
    (registers : ∀ k, 17 ≤ k → k ≤ 22 → after.nr k = before.nr k)
    (lower : 17 ≤ j) (upper : j ≤ 20),
    bernsteinRootInputEnd after j = bernsteinRootInputEnd before j) ∧
  (∀ {buffer : ArithmeticState} {before after : ℕ}
    (reservation : BernsteinRootReservation buffer before) (cursor : before ≤ after),
    BernsteinRootReservation buffer after) ∧
  (∀ {buffer : ArithmeticState} {cursor j : ℕ}
    (reservation : BernsteinRootReservation buffer cursor)
    (lower : 17 ≤ j) (upper : j ≤ 20),
    buffer.nr j+buffer.nr (j+4) ≤ bernsteinRootInputEnd buffer j) ∧
  (∀ {decomposer : OnlineProgram} {leftEntry rightEntry n m : ℕ}
    {regs : List (Bool × ℕ)} {φ : ℝ} {G : Graph} {machine leftRoot rightRoot : ArithmeticState}
    (left : BernsteinRootBuffers decomposer leftEntry regs n m φ G machine leftRoot)
    (right : BernsteinRootBuffers decomposer rightEntry regs n m φ G machine rightRoot)
    (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 22),
    left.buffer.nr j = right.buffer.nr j) ∧
  (∀ (lead tail child : OnlineProgram) (callback slots n m T ticks : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (window : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[i] (s,tapes)).1
      lead.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry lead.length child child.length),
    ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[ticks] (s,tapes)).1.machine.rr 62 =
      s.machine.rr 62) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T ticks : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ ((schedulerParkCode pre.length regs ++
      schedulerReconcileCode (pre.length+14*regs.length+24) dispatch).map .core) ++ post)
    (window : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+
        ((schedulerParkCode pre.length regs ++ schedulerReconcileCode (pre.length+14*regs.length+24) dispatch).map
          OnlineInstruction.core).length),
    ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.rr 62 = s.machine.rr 62) ∧
  (∀ {regs : List (Bool × ℕ)} {bank : Bool} {j : ℕ},
    (bank,childReg j) ∈ schedulerPhysicalRegisters regs ↔ (bank,j) ∈ regs) ∧
  (∀ (lead tail child : OnlineProgram) (callback : ℕ) (regs : List (Bool × ℕ))
    (leading : ∀ op ∈ lead, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (following : ∀ op ∈ tail, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (native : ∀ op ∈ child, ∀ r, destination op = some r → r ∈ regs),
    ∀ op ∈ compiledSchedulerChild lead callback child tail,
      ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs) ∧
  (∀ (front decomposer child coordinator : OnlineProgram)
    (onRoot onChild : ℕ) (regs : List (Bool × ℕ))
    (leading : ∀ op ∈ front, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (following : ∀ op ∈ coordinator, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (root : ∀ op ∈ decomposer, ∀ r, destination op = some r → r ∈ regs)
    (piece : ∀ op ∈ child, ∀ r, destination op = some r → r ∈ regs),
    ∀ op ∈ schedulerProgram front decomposer child coordinator onRoot onChild,
      ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs) ∧
  (∀ (P : OnlineProgram) (regs : List (Bool × ℕ))
    (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (time pc : ℕ),
    RegistersSupported regs (activeChildState
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine pc)) ∧
  (∀ {lead tail child : OnlineProgram} {slots callback n m T mount selected ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[i] start).1)
      mount callback lead.length (schedulerChildEntry lead.length child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[mount] start).1.machine.nr 1 = selected),
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[i] start).1.machine.nr 1 = selected) ∧
  (∀ {P code : OnlineProgram} {addr : ℕ} (block : SchedulerBlockAt P addr code),
    ∃ pre post : OnlineProgram, pre.length = addr ∧ P = pre++code++post) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let rootEntry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let childEntry := rootEntry+schedulerBodyLength decomposer
    let coordinator := childEntry+schedulerBodyLength child
    let targets := schedulerReturnTargets rootEntry decomposer child
    let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    ∃ pre post : OnlineProgram, pre.length = loc.birth ∧
      P = pre++schedulerBirthLaunchCode loc.birth childEntry regs++post) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := entry+schedulerBodyLength decomposer+schedulerBodyLength child
    let targets := schedulerReturnTargets entry decomposer child
    let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
    let gate := (bernsteinSchedulerProgram C K samplingK d decomposer true).length+2
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    ∃ pre post : OnlineProgram, pre.length = loc.replay ∧
      P = pre++(schedulerFrameReplayCode loc.replay gate loc.erase loc.birth).map .core++post) ∧
  (∀ (pre post : OnlineProgram) (gate erase birth childPC bits root floor slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key : ℕ)
    (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (unread : Fin (slots+1) → BucketTape) (forbidden : List ℕ)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (running : s.done = false) (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨
      pre.length+(schedulerFrameReplayCode pre.length gate erase birth).length ≤ pc),
    let P := pre++(schedulerFrameReplayCode pre.length gate erase birth).map .core++post
    let ticks := 4*bits+48
    let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = birth ∧ t.machine.halted = false ∧
      SchedulerBirthPayload t.machine parents edges ∧ t.machine.nr 27 = key ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
      (∀ j, j ∈ ([38,41,59] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (gate erase birth childPC bits root floor slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key id : ℕ)
    (rest : List PieceEdit) (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (forbidden : List ℕ)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.eraseEdge key id::rest) s)
    (running : s.done = false) (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨
      pre.length+(schedulerFrameReplayCode pre.length gate erase birth).length ≤ pc),
    let P := pre++(schedulerFrameReplayCode pre.length gate erase birth).map .core++post
    let ticks := 4*bits+38
    let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = erase ∧ t.machine.halted = false ∧
      t.machine.nr 27 = key ∧ t.machine.nr 15 = id ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      t.machine.nr 59 = s.machine.nr 59) ∧
  (∀ (pre post : OnlineProgram) (entry slots n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (unread : Fin (slots+1) → BucketTape) (parents : List ℕ) (piece : Graph)
    (forbidden : List ℕ)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (payload : SchedulerBirthPayload s.machine parents piece)
    (positive : 0 < s.machine.nr 59) (fits : s.machine.nr 59 < 2^s.machine.nr 2)
    (freshNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (used : (true,2000) ∈ regs)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (excluded : ∀ address ∈ forbidden, address < pre.length ∨
      pre.length+(schedulerBirthLaunchCode pre.length entry regs).length ≤ address),
    let P := pre++schedulerBirthLaunchCode pre.length entry regs++post
    let ticks := ((regs.length+1)*(4*s.machine.nr 2+11)+4)+
      ((12*s.machine.nr 2+45)+(7*s.machine.nr 10+26*s.machine.nr 11+43))
    let mounted := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      mounted.machine.pc = entry ∧ mounted.done = false ∧ mounted.machine.halted = false ∧
      mounted.machine.nr 1 = s.machine.nr 59 ∧ mounted.machine.nr 59 = s.machine.nr 59+1 ∧
      ChildInputArrays mounted.machine parents.length piece.length (s.machine.rm (s.machine.nr 57)) piece ([],[])) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    ∀ op ∈ bernsteinInitializedSchedulerProgram C K samplingK d decomposer, ∀ r,
      destination op = some r → r ∈ schedulerPhysicalRegisters regs)) ∧
  ((∀ (leading trailing child : OnlineProgram) (coord pc : ℕ)
    (op phys : ArithmeticInstruction) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (fetch : child[pc]? = some (.core op)) (hd : s.done = false) (hl : s.machine.halted = false)
    (log : ChildLogConfigured s.machine),
    let entry := schedulerChildEntry leading.length child
    s.machine.pc = entry pc → schedulerChildOp entry coord pc (.core op) = [.core phys] →
    let dest := arithmeticStep (onlineCoreCode child) (activeChildState s.machine pc)
    let t := onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω s
    t = {s with machine := t.machine, work := s.work+1} ∧
      t.machine.pc = entry dest.pc ∧ activeChildState t.machine dest.pc = dest ∧
      ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine pc))) ∧
  (∀ (leading trailing child : OnlineProgram) (coord pc : ℕ)
    (op : ArithmeticInstruction) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (fetch : child[pc]? = some (.core op))
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc) (hd : s.done = false)
    (hl : s.machine.halted = false) (hc : s.machine.nr 1 < 2^s.machine.nr 2)
    (log : ChildLogConfigured s.machine),
    ∃ ticks ≤ 4*s.machine.nr 2+18,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := arithmeticStep (onlineCoreCode child) (activeChildState s.machine pc)
      t = {s with machine := t.machine, work := s.work+ticks} ∧
        t.machine.pc = schedulerChildEntry leading.length child c.pc ∧ activeChildState t.machine c.pc = c ∧
        ChildRunFrame s.machine t.machine ∧
        ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine pc)) ∧
        (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
          schedulerChildEntry leading.length child pc ≤ q.machine.pc ∧
          q.machine.pc < schedulerChildEntry leading.length child (pc+1))) ∧
  (∀ (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (hd : s.done = false) (hl : s.machine.halted = false) (alive : ch.done = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (mach : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (hc : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine) (op : OnlineInstruction)
    (fetch : child[ch.machine.pc]? = some op) (ordinary : op ≠ .yield)
    (draw : ∀ dst, op = .uniform dst → ω s.history.2.2.length = childTape ch.history.2.2.length),
    ∃ ticks ≤ 4*s.machine.nr 2+18,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := onlineStep child cn cm cb cT η childG childDec childS childTape ch
      let history := match op with
        | .uniform _ => (s.history.1,s.history.2.1,s.history.2.2 ++ [ω s.history.2.2.length])
        | _ => s.history
      t = {s with machine := t.machine, work := s.work+ticks, history := history} ∧
        t.machine.pc = schedulerChildEntry leading.length child c.machine.pc ∧
      activeChildState t.machine c.machine.pc = c.machine ∧ ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (schedulerInstructionStores op ch.machine) ∧
      (∀ dst, op = .uniform dst → ticks = 1) ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        schedulerChildEntry leading.length child ch.machine.pc ≤ q.machine.pc ∧
        q.machine.pc < schedulerChildEntry leading.length child (ch.machine.pc+1))) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : OnlineInstruction)
    (hd : s.done = false) (hl : s.machine.halted = false) (fetch : P[s.machine.pc]? = some op)
    (ordinary : op ≠ .yield),
    ChildStoreTrace s.machine (schedulerInstructionStores op s.machine)
      (onlineStep P n m b T ε G dec S ω s).machine) ∧
  (∀ (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (ready : ChildReady (schedulerChildEntry leading.length child) cn cm η childG ω childTape s ch)
    (k : ℕ),
    let f := onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω
    let g := onlineStep child cn cm cb cT η childG childDec childS childTape
    (∀ i < k, let c := g^[i] ch
      c.done = false ∧ c.machine.halted = false ∧ ∃ op, child[c.machine.pc]? = some op ∧ op ≠ .yield) →
    ∃ ticks ≤ k*(4*s.machine.nr 2+18), ∃ stores, let t := f^[ticks] s
      ChildReady (schedulerChildEntry leading.length child) cn cm η childG ω childTape t (g^[k] ch) ∧
      ChildRunFrame s.machine t.machine ∧ t.work = s.work+ticks ∧ t.outputs = s.outputs ∧
      t.G = s.G ∧ t.message = s.message ∧ t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + (g^[k] ch).history.2.2.length ∧
      ChildLogSegment s.machine t.machine stores ∧ ChildStoreTrace ch.machine stores (g^[k] ch).machine ∧
      stores.length ≤ k ∧
      (∀ i < ticks, f^[i] s ∈ schedulerDrawStates (compiledSchedulerChild leading coord child trailing) →
        (f^[i] s).machine.nr 1 = s.machine.nr 1) ∧
      (∀ i < ticks, leading.length ≤ (f^[i] s).machine.pc ∧
        (f^[i] s).machine.pc < schedulerChildEntry leading.length child child.length)) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (running : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).done = false)
    (live : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).machine.halted = false),
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).work = s.work+ticks) ∧
  (∀ (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (ready : ChildReady (schedulerChildEntry leading.length child) cn cm η childG ω childTape s ch)
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm cb cT η childG childDec childS childTape)^[i] ch).outputs.length),
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm cb cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm cb cT η childG childDec childTape v
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v.history.2.2.length ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ ChildLogSegment s.machine t.machine stores ∧
      ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      t.done = false ∧ t.machine.halted = false ∧
      (∀ i < ticks, (onlineStep (compiledSchedulerChild leading coord child trailing)
        n m b T ε G dec S ω)^[i] s ∈ schedulerDrawStates (compiledSchedulerChild leading coord child trailing) →
        ((onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s).machine.nr 1 =
          s.machine.nr 1) ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        leading.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry leading.length child child.length)) ∧
  (∀ (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (outer childTape : ℕ → ℝ) (s ch : InteractionState)
    (pc : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (machine : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine)
    (running : s.done = false)
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm cb cT η childG childDec childS childTape)^[i] ch).outputs.length),
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm cb cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm cb cT η childG childDec childTape v
      let P := compiledSchedulerChild leading coord child trailing
      (∀ i, ch.history.2.2.length+i < v.history.2.2.length →
        outer (s.history.2.2.length+i) = childTape (ch.history.2.2.length+i)) →
      let t := (onlineStep P n m b T ε G dec S outer)^[ticks] s
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v.history.2.2.length ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ ChildLogSegment s.machine t.machine stores ∧
      ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      t.done = false ∧ t.machine.halted = false ∧
      (∀ i < ticks, (onlineStep P n m b T ε G dec S outer)^[i] s ∈ schedulerDrawStates P →
        ((onlineStep P n m b T ε G dec S outer)^[i] s).machine.nr 1 = s.machine.nr 1) ∧
      (∀ i < ticks, let q := (onlineStep P n m b T ε G dec S outer)^[i] s
        leading.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry leading.length child child.length)) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (seen : Fin (slots+1) → ℕ) (ω : BucketTape) (ticks : ℕ)
    (stream : ∀ i, tapes (schedulerActiveSlot slots s) (seen (schedulerActiveSlot slots s)+i) =
      ω (s.history.2.2.length+i))
    (only : ∀ i < ticks,
      let u := (onlineStep P n m 0 T ε G false S ω)^[i] s
      u ∈ schedulerDrawStates P → u.machine.nr 1 = s.machine.nr 1),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let slot := schedulerActiveSlot slots s
    counter^[ticks] (s,seen) = (t,Function.update seen slot (seen slot+(t.history.2.2.length-s.history.2.2.length)))) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (seen : Fin (slots+1) → ℕ) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    counter^[ticks] (s,seen) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,seen)) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape) (ticks : ℕ)
    (empty : (interaction P n m 0 T ε G false S (tapes 0) ticks).history.2.2 = []),
    let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    routed^[ticks] (({G := G} : InteractionState),tapes) =
      (interaction P n m 0 T ε G false S (tapes 0) ticks,tapes)) ∧
  (∀ (slots : ℕ) (leading trailing child : OnlineProgram)
    (coord n m T cn cm cT : ℕ) (ε η : ℝ) (G childG : Graph) (childDec : Bool)
    (S childS : Strategy) (s ch : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (childTape : BucketTape)
    (pc : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (machine : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine)
    (running : s.done = false)
    (tape : tapes (schedulerActiveSlot slots s) = fun i => childTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm 0 cT η childG childDec childS childTape)^[i] ch).outputs.length),
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm 0 cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm 0 cT η childG childDec childTape v
      let P := compiledSchedulerChild leading coord child trailing
      let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun u => popActivationTape (schedulerActiveSlot slots u))
      let t := ((routed^[ticks]) (s,tapes)).1
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine stores ∧ ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ v.work = ch.work+k ∧
      t.done = false ∧ t.machine.halted = false ∧
      ((routed^[ticks]) (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots s) (fun i => childTape (v.history.2.2.length+i)) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let slot := schedulerActiveSlot slots s
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(v.history.2.2.length-ch.history.2.2.length)))) ∧
      (∀ i < ticks, let q := ((routed^[i]) (s,tapes)).1
        leading.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry leading.length child child.length) ∧
      (∀ i < ticks, let q := ((routed^[i]) (s,tapes)).1
        q ∈ schedulerDrawStates P → q.machine.nr 1 = s.machine.nr 1))) ∧
  ((∀ (pre post : OnlineProgram) (samplingK entry bits n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (active : 0 < s.machine.nr 1),
    let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
    let ticks := 4+(2*(4*s.machine.nr 2+6)+10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
      t.machine.pc = pre.length+32 ∧ ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
      t.machine.rr 62 = (10000*(samplingK*bits^2) : ℕ) ∧ t.machine.rr 63 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 42 ≤ j → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, j ≤ 59 ∨ 64 ≤ j → t.machine.rr j = s.machine.rr j) ∧
      t.machine.nr 38 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0) ∧
  (∀ (pre post : OnlineProgram) (samplingK entry bits n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (active : 0 < s.machine.nr 1) (unit : UnweightedInput G)
    (room : s.machine.nr 58+childInputCells n G.length ≤ s.machine.nr 56),
    let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
    let ticks := 64+8*s.machine.nr 2+26*G.length
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧ t.machine.pc = entry ∧
      ChildInputArrays t.machine n m (s.machine.rr 6) G ([],[]) ∧
      ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
      t.machine.nr 58 = s.machine.nr 58+childInputCells n G.length ∧
      t.machine.rr 62 = (10000*(samplingK*bits^2) : ℕ) ∧ t.machine.rr 63 = 0 ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 42 ≤ j ∧ j ≠ 58 → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, 64 ≤ j → t.machine.rr j = s.machine.rr j) ∧
      (∀ i, i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i → t.machine.nm i = s.machine.nm i) ∧
      (∀ i, (i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i) → i ≠ s.machine.nr 57 →
        t.machine.rm i = s.machine.rm i) ∧ DecomposerInputLayout (s.machine.nr 58) G.length t.machine ∧
      (s.machine.nr 57 < s.machine.nr 58 → t.machine.rm (t.machine.nr 57) = s.machine.rr 7) ∧
      t.machine.nr 38 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0) ∧
  (∀ {s : ArithmeticState} (empty : SchedulerEmptyLedger s) (key : ℕ),
    s.nm (pieceContextAddress s key) = 0) ∧
  (∀ {s : ArithmeticState} (empty : SchedulerEmptyLedger s) (key : ℕ),
    s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) = 0) ∧
  (∀ (C K samplingK d n m T : ℕ)
    (P continuation : OnlineProgram)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (hn : 0 < n) (dense : n < m) (capacity : G.length ≤ m) (unit : UnweightedInput G)
    (linked : unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = P)
    («prefix» :
      let front := schedulerInitializedPrefix C K d
      let entry := front.length+(schedulerBootCode 0 samplingK 0).length
      (front++schedulerBootCode front.length samplingK entry) <+: P),
    let b := capacityBits m
    let bits := (d+1)*b
    let front := schedulerInitializedPrefix C K d
    let entry := front.length+(schedulerBootCode 0 samplingK 0).length
    let time := (5*b+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*G.length)
    let t := interaction P n m 0 T ε G false S ω time
    t.machine.pc = entry ∧ t.done = false ∧ t.G = G ∧ t.outputs = [] ∧ t.work = time ∧
      t.history = ([],[],[]) ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 1 < 2^t.machine.nr 2 ∧
      activeChildState t.machine 0 = ({} : ArithmeticState) ∧
      ChildInputArrays t.machine n m (schedulerConductance K m) G ([],[]) ∧ ChildLogConfigured t.machine ∧
      t.machine.nr 56 = 32*2^bits ∧ t.machine.nr 57 = 8*2^bits ∧ SchedulerEmptyLedger t.machine ∧
      DecomposerInputLayout (18*2^bits) G.length t.machine ∧
      t.machine.nr 58 = 18*2^bits+childInputCells n G.length ∧ t.machine.nr 63 = 0 ∧
      t.machine.rm (t.machine.nr 57) = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.machine.halted = false ∧
      t.machine.nr 38 = ledgerLogAddress bits (32*2^bits) 0 ∧
      t.machine.rr 62 = (10000*(samplingK*b^2) : ℕ)) ∧
  (∀ (C K samplingK d n m T slots : ℕ)
    (P decomposer continuation : OnlineProgram) (ε : ℝ) (G : Graph) (S rootStrategy : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (rootSlot : 1 ≤ slots)
    (hn : 0 < n) (dense : n < m) (capacity : G.length ≤ m) (unit : UnweightedInput G)
    (sourceYields : ∃ k, 0 < (interaction decomposer n m 0 T (schedulerConductance K m) G false
      rootStrategy (tapes ⟨1,by omega⟩) k).outputs.length)
    (linked : unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = P)
    (layout :
      let front := schedulerInitializedPrefix C K d
      let entry := front.length+(schedulerBootCode 0 samplingK 0).length
      let boot := schedulerBootCode front.length samplingK entry
      let child := configurableAdditiveProgram 2000 2001
      let callback := entry+schedulerBodyLength decomposer+schedulerBodyLength child
      ∃ tail, P = compiledSchedulerChild (front++boot) callback decomposer tail),
    SchedulerFirstDecomposition C K samplingK d n m T slots P decomposer ε G S rootStrategy tapes rootSlot) ∧
  (∀ (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (dispatch childPC n m T slots : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (hp : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (room : metadataHead s.machine+9 ≤ s.machine.nr 56),
    let P := pre ++ schedulerDecompositionCallback pre.length dispatch regs ++ post
    let ticks := regs.length*(4*s.machine.nr 2+11)+24+(2*(4*s.machine.nr 2+6)+8)+3
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S (fun _ => 0))^[ticks] s,tapes)) ∧
  (∀ (C K samplingK d n m T slots : ℕ)
    (decomposer : OnlineProgram) (ε : ℝ) (G : Graph) (S rootStrategy : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (rootSlot : 1 ≤ slots)
    (hn : 0 < n) (dense : n < m) (capacity : G.length ≤ m) (unit : UnweightedInput G)
    (sourceYields : ∃ k, 0 < (interaction decomposer n m 0 T (schedulerConductance K m) G false
      rootStrategy (tapes ⟨1,by omega⟩) k).outputs.length),
    SchedulerFirstDecomposition C K samplingK d n m T slots
      (bernsteinInitializedSchedulerProgram C K samplingK d decomposer) decomposer ε G S rootStrategy tapes rootSlot)) := by sorry

end AdaptiveRefresh.Main.Reduction

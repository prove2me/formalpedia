-- Prove2me | Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_checkpoint_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T17:11:06.099476+00:00
-- url     : https://prove2.me/theorems/8a756f15-3534-5e52-a947-0b28470262b5
-- title:
--   The scheduler preserves source and sampler checkpoints across output publication
-- statement:
--   The replay and delivery steps retain the observations, work charges, and graph records required at each published output.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
import Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch
import Definitions.hex_a6.hex_85.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseTimeline

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation
open private capacityLogFactor additiveScaleConstant from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open VehicleRoutingSurvey.Routing Classical
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
open VehicleRoutingSurvey.Routing Classical AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_checkpoint_specifications :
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
  (∀ {P : OnlineProgram} {C φ : ℝ} {n m T : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {tick : ℕ} {frame : Snapshot}
    (success : SuccessfulDecomposition P C φ n m T G strategy tape)
    (running : (interaction P n m 0 T φ G false strategy tape tick).done = false)
    (live : (interaction P n m 0 T φ G false strategy tape tick).machine.halted = false)
    (yield : let before := interaction P n m 0 T φ G false strategy tape tick
      P[before.machine.pc]? = some .yield)
    (reported : let before := interaction P n m 0 T φ G false strategy tape tick
      (pausedYield P n m 0 T φ G false tape before).outputs = [frame]),
    ∃ finish later, (interaction P n m 0 T φ G false strategy tape finish).outputs = frame::later ∧
      ValidDecompositionTrace C φ n m [] (frame::later) ∧
      (frame.work : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      (frame.H.length : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      ((interaction P n m 0 T φ G false strategy tape finish).done = true ∨
        ¬ UnweightedInput (interaction P n m 0 T φ G false strategy tape finish).G)) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {parked : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (message : EncodedUpdate) (reply : strategy parked.history = message),
    resumeYield n m 0 T false parked message = interaction P n m 0 T φ G false strategy tape (source.tick+1)) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root parent : InteractionState} {prior : Snapshot}
    (source : BernsteinSourceYield P n m T φ G strategy tape root)
    (delivery : deliver n m 0 false prior.G parent.message = some parent.G)
    (graph : root.G = prior.G) (count : root.outputs.length = parent.outputs.length)
    (room : parent.outputs.length < T+1),
    let ch := resumeYield n m 0 T false root parent.message
    ch.done = false ∧ ch.G = parent.G ∧ ch.message = parent.message) ∧
  (∀ {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m : ℕ}
    {φ : ℝ} {G : Graph} {s q : ArithmeticState} {root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root)
    (move : q = {s with pc := q.pc}),
    ∃ next : BernsteinRootBuffers decomposer entry regs n m φ G q root, next.buffer = saved.buffer ∧ next.oldMessage = saved.oldMessage) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {parked : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (message : EncodedUpdate) (reply : strategy parked.history = message) (ticks : ℕ)
    (running : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      v.done = false)
    (live : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      v.machine.halted = false)
    (atYield : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      P[v.machine.pc]? = some .yield),
    let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
    ∃ next : BernsteinSourceYield P n m T φ G strategy tape (pausedYield P n m 0 T φ G false tape v),
      next.tick = ticks+(source.tick+1)) ∧
  (∀ {P : OnlineProgram} {φ : ℝ} {n m T finish : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    (ended : (interaction P n m 0 T φ G false strategy tape finish).done = true ∨
      ¬ UnweightedInput (interaction P n m 0 T φ G false strategy tape finish).G) (start : ℕ)
    (running : (interaction P n m 0 T φ G false strategy tape start).done = false)
    (unitPrefix : ∀ k ≤ start, UnweightedInput (interaction P n m 0 T φ G false strategy tape k).G),
    let ch := interaction P n m 0 T φ G false strategy tape start
    ∃ frame later, (interaction P n m 0 T φ G false strategy tape finish).outputs = ch.outputs++frame::later) ∧
  (∀ {P : OnlineProgram} {C φ : ℝ} {n m T : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    (success : SuccessfulDecomposition P C φ n m T G strategy tape) (start : ℕ)
    (running : (interaction P n m 0 T φ G false strategy tape start).done = false)
    (unitPrefix : ∀ k ≤ start, UnweightedInput (interaction P n m 0 T φ G false strategy tape k).G),
    let ch := interaction P n m 0 T φ G false strategy tape start
    ∃ finish frame later, (interaction P n m 0 T φ G false strategy tape finish).outputs =
      ch.outputs++frame::later ∧ ValidDecompositionTrace C φ n m []
        (interaction P n m 0 T φ G false strategy tape finish).outputs) ∧
  (∀ {decomposer : OnlineProgram} {n m T : ℕ} {C φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} {pieces : List PieceBatch}
    (prior : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (source : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (unitPrefix : ∀ i ≤ source.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (message : EncodedUpdate) (reply : strategy root.history = message)
    (running : (resumeYield n m 0 T false root message).done = false)
    (accepted : UnweightedInput (resumeYield n m 0 T false root message).G),
    ∃ frame later, prior.remaining = frame::later ∧
      (interaction decomposer n m 0 T φ G false strategy tape prior.finish).outputs =
        (interaction decomposer n m 0 T φ G false strategy tape (source.tick+1)).outputs++frame::later ∧
      ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) (frame::later)) ∧
  (∀ {decomposer : OnlineProgram} {n m T : ℕ} {C φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root next : InteractionState} {pieces nextPieces : List PieceBatch} {expected observed : Snapshot} {later : List Snapshot}
    (prior : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (cursor : BernsteinSourceYield decomposer n m T φ G strategy tape next)
    (unitPrefix : ∀ i ≤ cursor.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (hasFrame : prior.remaining = expected::later) (published : next.outputs = root.outputs++[observed])
    (certified : ValidDecompositionTrace C φ n m (nextPieces.map PieceBatch.checkpoint) later),
    ∃ cursor : BernsteinSourceContinuation decomposer n m T C φ G strategy tape next nextPieces,
      cursor.finish = prior.finish ∧ cursor.remaining = later)) ∧
  ((∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s} {unread : Fin (slots+1) → BucketTape}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archived : BernsteinSamplerArchive strength maxBirth slots B η ledger unread authority),
    BernsteinSamplerArchive strength maxBirth slots B η ledger unread) ∧
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches following : List PieceBatch} {s t : ArithmeticState}
    {before : SchedulerLiveLedger regs batches s} {after : SchedulerLiveLedger regs following t}
    {unread future : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η before unread authority)
    (batch : PieceBatch) (member : batch ∈ batches)
    (slotAt : after.slot batch.start.key = before.slot batch.start.key)
    (pausedAt : after.paused batch.start.key = before.paused batch.start.key)
    (tape : ∀ fit : before.slot batch.start.key < slots+1,
      future ⟨after.slot batch.start.key,by rwa [slotAt]⟩ = unread ⟨before.slot batch.start.key,fit⟩),
    ∃ fit : after.slot batch.start.key < slots+1,
      ∃ actual : BernsteinLiveSampler strength maxBirth B η batch (after.paused batch.start.key),
        let shifted := future ⟨after.slot batch.start.key,fit⟩ =
          (fun i => actual.tape ((after.paused batch.start.key).history.2.2.length+i))
        match authority with
        | none => shifted
        | some valid => shifted ∧ valid (after.slot batch.start.key) actual.strategy actual.tape) ∧
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches following : List PieceBatch} {s t : ArithmeticState}
    {before : SchedulerLiveLedger regs batches s} {after : SchedulerLiveLedger regs following t}
    {unread future : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η before unread authority)
    (included : ∀ b ∈ following, b ∈ batches)
    (slot : ∀ b ∈ following, after.slot b.start.key = before.slot b.start.key)
    (paused : ∀ b ∈ following, after.paused b.start.key = before.paused b.start.key)
    (tape : future = unread),
    BernsteinSamplerArchive strength maxBirth slots B η after future authority) ∧
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s} {streams : Fin (slots+1) → BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ledger streams),
    ∀ b ∈ batches, (readOutput (ledger.paused b.start.key).machine).length ≤ maxBirth) ∧
  (∀ {strength maxBirth slots key : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs batches s}
    {next : SchedulerLiveLedger regs (advancePieceBatches batches (.remove key)) t}
    {unread : Fin (slots+1) → BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread)
    (slotsKept : ∀ other, other ≠ key → next.slot other = old.slot other)
    (paused : next.paused = old.paused),
    BernsteinSamplerArchive strength maxBirth slots B η next unread) ∧
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    {unread : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread authority)
    (batches : after = before) (slotsKept : next.slot = old.slot) (paused : next.paused = old.paused),
    BernsteinSamplerArchive strength maxBirth slots B η next unread authority) ∧
  (∀ {strength maxBirth slots key : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {parents : List ℕ} {edges : Graph} {batches : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs batches s}
    {next : SchedulerLiveLedger regs (advancePieceBatches batches (.create key parents edges)) t}
    {unread following : Fin (slots+1) → BucketTape} {strategy : Strategy} {tape : BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread)
    (freshKey : ∀ b ∈ batches, b.start.key ≠ key)
    (used : s.nr 59 < slots+1) (slot : next.slot key = s.nr 59)
    (others : ∀ other, other ≠ key → next.slot other = old.slot other ∧ next.paused other = old.paused other)
    (shifted : following = Function.update unread ⟨s.nr 59,used⟩
      (fun i => tape ((next.paused key).history.2.2.length+i)))
    (checkpoint : Nonempty (SchedulerSamplerCheckpoint strength η (initialPieceBatch (newPiece key parents edges))
      strategy tape (next.paused key)))
    (capacity : edges.length ≤ maxBirth)
    (validBirth : ValidGraph parents.length edges) (unitBirth : UnweightedInput edges)
    (unitTape : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1)
    (ordinal : (next.paused key).outputs.length = 1)
    (success : Successful (sampledRefreshProgram strength) B parents.length edges.length 0 edges.length η edges true strategy
      (fun live H => opNorm (laplacian parents.length H-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) tape),
    BernsteinSamplerArchive strength maxBirth slots B η next following) ∧
  (∀ {strength maxBirth slots id : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s t : ArithmeticState} {b : PieceBatch}
    {old : SchedulerLiveLedger regs batches s}
    {next : SchedulerLiveLedger regs (advancePieceBatches batches (.eraseEdge b.start.key id)) t}
    {unread following : Fin (slots+1) → BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread) (member : b ∈ batches)
    (actual : BernsteinLiveSampler strength maxBirth B η b (old.paused b.start.key))
    (fit : old.slot b.start.key < slots+1) (slotsKept : next.slot = old.slot)
    (others : ∀ other, other ≠ b.start.key → next.paused other = old.paused other)
    (shifted : following = Function.update unread ⟨old.slot b.start.key,fit⟩
      (fun i => actual.tape ((next.paused b.start.key).history.2.2.length+i)))
    (checkpoint : Nonempty (SchedulerSamplerCheckpoint strength η {b with erasedRev := id::b.erasedRev}
      actual.strategy actual.tape (next.paused b.start.key)))
    (published : (next.paused b.start.key).outputs.length = (old.paused b.start.key).outputs.length+1)
    (removed : ({b with erasedRev := id::b.erasedRev} : PieceBatch).checkpoint.live.length+1 =
      b.checkpoint.live.length),
    BernsteinSamplerArchive strength maxBirth slots B η next following)) ∧
  ((∀ (B : ResourceBounds) (hB : PositiveBounds B)
    {C K ε : ℝ} (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (n m : ℕ),
    let L := logCapacity m
    let η := schedulerAccuracy C (schedulerConductance K m) ε
    let a := B.sizeAccuracyExponent
    let l := B.sizeLogExponent
    B.sizeConstant * L ^ l * η⁻¹ ^ a * (C * n * L ^ 3) ≤
      (B.sizeConstant * C * (additiveScaleConstant C K) ^ a) *
        n * L ^ (l + 20 * a + 3) * ε⁻¹ ^ a) ∧
  (∀ {C K ε : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hε : 0 < ε) (m exponent : ℕ),
    let L := logCapacity m
    let η := schedulerAccuracy C (schedulerConductance K m) ε
    L^exponent * η⁻¹^4 ≤ additiveScaleConstant C K ^ 4 * L^(exponent+80) * ε⁻¹^4) ∧
  (∀ {C K sizeRate initRate workRate decompositionRate : ℝ}
    (hC : 0 < C) (hK : 0 < K) (size : 0 < sizeRate) (startup : 0 < initRate) (work : 0 < workRate)
    (decomposition : 0 ≤ decompositionRate) (initLog workLog : ℕ),
    PositiveBounds (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog)) ∧
  (∀ (C K sizeRate initRate workRate decompositionRate ε : ℝ)
    (hC : 0 < C) (hK : 0 < K) (rate : 0 < sizeRate) (hε : 0 < ε)
    (initLog workLog n m : ℕ),
    let η := schedulerAccuracy C (schedulerConductance K m) ε
    let A := sizeRate*logCapacity m^4*η⁻¹^2
    A*(C*n*logCapacity m^3) ≤
      sizeBudget (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog) n m ε) ∧
  (∀ (C K sizeRate workRate decompositionRate ε : ℝ)
    (startupRate rootRate : ℝ) (startup : 0 ≤ startupRate) (root : 0 ≤ rootRate)
    (positive : 0 < ε) (small : ε ≤ 1) (startupLog updateLog n m : ℕ)
    (rows decomposerWork total : ℝ)
    (records : rows ≤ rootRate*(n+m+1)*logCapacity m^9)
    (rootCost : decomposerWork ≤ rootRate*(n+m+1)*logCapacity m^9)
    (cost : total ≤ startupRate*logCapacity m^startupLog*ε⁻¹^4*(rows+decomposerWork+(n+m+1))),
    total ≤ initBudget
      (bernsteinResourceBounds C K sizeRate (startupRate*(2*rootRate+1)) workRate decompositionRate
        (9+startupLog) updateLog) n m ε) ∧
  (∀ (C K sizeRate initRate workRate decompositionRate ε : ℝ)
    (work : 0 ≤ workRate) (pos : 0 < ε) (small : ε ≤ 1) (initLog workLog m j : ℕ)
    (rows decomposerWork total : ℝ)
    (records : rows ≤ decompositionRate*(j+1)*logCapacity m^19)
    (rootCost : decomposerWork ≤ decompositionRate*(j+1)*logCapacity m^19)
    (cost : total ≤ workRate*logCapacity m^workLog*ε⁻¹^4*(rows+decomposerWork+(j+1))),
    total ≤ updateBudget (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog) m j ε) ∧
  (∀ (C K sizeRate initRate workRate decompositionRate ε : ℝ) (initLog workLog m frames : ℕ)
    {rootRate administrativeRate loadRate eraseRate rows sourceWork total : ℕ}
    (charge : SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate rows sourceWork frames total)
    (positive : 0 < ε) (small : ε ≤ 1) (nonnegative : 0 ≤ workRate)
    (rate : ((rootRate+administrativeRate+max loadRate (2*eraseRate) : ℕ) : ℝ) ≤
      workRate*logCapacity m^workLog*ε⁻¹^4)
    (rowsBound : (rows : ℝ) ≤ decompositionRate*(frames+1)*logCapacity m^19)
    (rootBound : (sourceWork : ℝ) ≤ decompositionRate*(frames+1)*logCapacity m^19),
    (total : ℝ) ≤ updateBudget (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog) m frames ε) ∧
  (∀ (d regs dispatchLimit m : ℕ) (native : ℝ) (ε : ℝ)
    (nativeNonneg : 0 ≤ native) (positive : 0 < ε) (small : ε ≤ 1) (dense : 2 ≤ m),
    let L := logCapacity m
    let bits := (d+1)*capacityBits m
    let n := ⌈native*L^88*ε⁻¹^4⌉₊
    let r := regs+dispatchLimit+1
    let rootRate := 128*r*(bits+1)
    let adminRate := 256*(bits+1)
    let birthRate := 1024*(regs+1)*(bits+1)^2*(n+1)
    let eraseRate := 2048*r*(bits+1)^2*(3*n+1)
    let bitScale := (d+1 : ℝ)*capacityLogFactor+1
    let coefficient := 32768*(r : ℝ)*bitScale^2*(native+2)
    ((rootRate+adminRate+max birthRate (2*eraseRate) : ℕ) : ℝ) ≤ coefficient*L^90*ε⁻¹^4) ∧
  (∀ (d regs dispatchLimit m : ℕ) (native ε : ℝ)
    (nonneg : 0 ≤ native) (positive : 0 < ε) (small : ε ≤ 1) (dense : 2 ≤ m),
    let bits := (d+1)*capacityBits m
    let nativeRate := ⌈native*logCapacity m^88*ε⁻¹^4⌉₊
    let birthRate := 1024*(regs+1)*(bits+1)^2*(nativeRate+1)
    let coefficient := 131072*(regs+dispatchLimit+1 : ℕ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(native+2)
    ((birthRate+512*(regs+1)*(bits+1) : ℕ) : ℝ) ≤ coefficient*logCapacity m^90*ε⁻¹^4)) ∧
  ((∀ {scan : FrameScanState} {edit : PieceEdit}
    {rest : List PieceEdit} {final : List PieceBatch} (ready : BernsteinReplayEdits scan (edit::rest) final),
    ∃ advanced : BernsteinReplayEdits (advanceFrameReplay scan edit) rest final,
      advanced.logical = advancePieceBatches ready.logical edit) ∧
  (∀ {scan : FrameScanState} {key id : ℕ} {rest : List PieceEdit}
    {final : List PieceBatch} (ready : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (kept : .remove key ∉ rest),
    ∃ b ∈ scan.batches, b.start.key = key ∧ ∃ e ∈ b.checkpoint.live, e.id = id) ∧
  (∀ {scan : FrameScanState} {key : ℕ} {parents : List ℕ} {edges : Graph}
    {rest : List PieceEdit} {final : List PieceBatch} (ready : BernsteinReplayEdits scan (.create key parents edges::rest) final),
    ∀ b ∈ scan.batches, b.start.key ≠ key) ∧
  (∀ {scan : FrameScanState} {key : ℕ} {parents : List ℕ} {edges : Graph}
    {rest : List PieceEdit} {final : List PieceBatch} (ready : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (kept : .remove key ∉ rest),
    ∃ b ∈ final, b.start = newPiece key parents edges) ∧
  (∀ {scan : FrameScanState} {key maxBirth : ℕ} {parents : List ℕ} {edges : Graph}
    {rest : List PieceEdit} {final : List PieceBatch}
    (ready : BernsteinReplayEdits scan (.create key parents edges::rest) final) (kept : .remove key ∉ rest)
    (valid : ∀ b ∈ final, ValidGraph b.start.parent.length b.start.live ∧
      UnweightedInput b.start.live ∧ b.start.live.length ≤ maxBirth),
    ValidGraph parents.length edges ∧ UnweightedInput edges ∧ edges.length ≤ maxBirth) ∧
  (∀ {scan : FrameScanState} {key : ℕ} {parents : List ℕ} {edges : Graph}
    {rest : List PieceEdit} {pieces final : List PieceBatch} {C φ : ℝ} {n m : ℕ} {G : Graph}
    (ready : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (kept : .remove key ∉ rest) (related : List.Forall₂ SamplerMatchesPiece pieces final)
    (valid : ValidDecomposition C φ n m G (pieces.map PieceBatch.checkpoint)),
    ValidGraph parents.length edges ∧ UnweightedInput edges) ∧
  (∀ {entry childPC bits floor key : ℕ} {parents : List ℕ} {rows edges : Graph} {rest : List PieceEdit}
    {s : InteractionState}
    (cursor : SchedulerFrameCursor entry childPC bits 1 floor rows (.create key parents edges::rest) s),
    edges.length ≤ rows.length) ∧
  (∀ {scan : FrameScanState} {edit : PieceEdit} {rest : List PieceEdit} {final : List PieceBatch}
    (ready : BernsteinReplayEdits scan (edit::rest) final)
    (liveEdit : match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest),
    (advanceFrameReplay scan edit).batches = advancePieceBatches scan.batches edit) ∧
  (∀ {scan : FrameScanState} {edit : PieceEdit} {rest : List PieceEdit}
    (ranks : scan.ranks = fun key => lastRemovalRank key (edit::rest))
    (skip : match edit with | .remove _ => True | .create key _ _ | .eraseEdge key _ => .remove key ∈ rest),
    (advanceFrameReplay scan edit).batches = scan.batches) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch)
    (births : ∀ e ∈ edits, e.isBirth)
    (unique : ((edits.foldl advancePieceBatches batches).map fun b => b.start.key).Nodup),
    applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint)) ∧
  (∀ {lower upper «protected» selected allocation : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper selected s t allocation) (range : «protected» ≤ upper),
    SchedulerPrivateArrays lower «protected» selected s t allocation) ∧
  (∀ {initial : Bool} {limit : ℕ} {origin s t : ArithmeticState}
    (mem : BernsteinReplayMemory initial limit origin s)
    (width : t.nr 2 = s.nr 2) (offset : t.nr 56 = s.nr 56)
    (allocation : s.nr 59 ≤ t.nr 59 ∧ t.nr 59 ≤ limit)
    (rootNat : contextBankView t.nm (s.nr 56) (s.nr 2) 1 = contextBankView s.nm (s.nr 56) (s.nr 2) 1)
    (rootReal : contextBankView t.rm (s.nr 56) (s.nr 2) 1 = contextBankView s.rm (s.nr 56) (s.nr 2) 1)
    (shadow : let ctx := 2^s.nr 2-1
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx)
    (future : ∀ ctx < limit, t.nr 59 ≤ ctx → ∀ i,
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i),
    BernsteinReplayMemory initial limit origin t) ∧
  (∀ {initial : Bool} {limit : ℕ} {origin s t : ArithmeticState}
    (mem : BernsteinReplayMemory initial limit origin s) (frame : SchedulerAdministrativeFrame s t),
    BernsteinReplayMemory initial limit origin t) ∧
  (∀ {initial : Bool} {limit selected : ℕ} {origin s t : ArithmeticState}
    (mem : BernsteinReplayMemory initial limit origin s) (frame : SchedulerPrivateTransition s t selected)
    (active : 2 ≤ selected) (allocated : selected < t.nr 59)
    (allocation : s.nr 59 ≤ t.nr 59 ∧ t.nr 59 ≤ limit),
    BernsteinReplayMemory initial limit origin t) ∧
  (∀ {initial : Bool} {limit : ℕ} {origin s t : ArithmeticState}
    (mem : BernsteinReplayMemory initial limit origin s) (frame : SchedulerRootRestoreFrame s t),
    BernsteinReplayMemory false limit t t)) ∧
  ((∀ {P : OnlineProgram} {slots decomposition piece n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread)),
    let monitored := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
    monitored.1.1 = s ∧ unreadActivationTapes full monitored.2 = unread) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    (rootProtected : decomposition ∈ forbidden) (childProtected : piece ∈ forbidden),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).1.2 =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).2 =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    {slot : Fin (slots+1)} {history : History}
    (observed : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume]),
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history (ticks+time)) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} (slot : Fin (slots+1))
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (inactive : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P) →
        schedulerActiveSlot slots q ≠ slot),
    let before := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
    let after := bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)
    after.1.2 slot = before.1.2 slot ∧ after.2 slot = before.2 slot) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)} {history : History}
    (observed : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (inactive : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P) →
        schedulerActiveSlot slots q ≠ slot)
    (noDelivery : ∀ i < ticks,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉ schedulerLiveEntry slots resume slot),
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history (ticks+time)) ∧
  (∀ (P : OnlineProgram) (slots decomposition piece resume n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)),
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot ([],[],[]) 0) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (callback : s.machine.pc = decomposition ∨ s.machine.pc = piece)
    (selected : s.machine.nr 1 = slot.val),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (time+1)).1.2 slot =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 slot+1) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (window : ∀ i < ticks,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉
        schedulerPauseEvent decomposition piece),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).1.2 =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2)) ∧
  ((∀ {strength maxBirth callbackRate virtualRate loadRate ticks id : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {old next : InteractionState}
    {before : BernsteinLiveSampler strength maxBirth B η batch old}
    {after : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (receipt : BernsteinDeletionReceipt old next callbackRate ticks) (prior : BernsteinSamplerWork before callbackRate)
    (sameStrategy : after.strategy = before.strategy) (sameTape : after.tape = before.tape)
    (records startup : ℕ) (startupBound : startup ≤ loadRate*records)
    (rate : ∀ j, updateBudget B batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1)),
    ∃ charge : BernsteinSamplerWork after callbackRate,
      charge.updates.deletions = prior.updates.deletions+1 ∧ charge.updates.physical = prior.updates.physical+ticks ∧
      let account := charge.updates.toWorkAccount records startup
      account.startupWork ≤ loadRate*account.creationRecords ∧ (account.deletions = 0 → account.deletionWork = 0) ∧
        account.deletionWork ≤ callbackRate*(3*virtualRate+1)*(account.deletions+1)) ∧
  (∀ {strength maxBirth callbackRate virtualRate birthRate ticks id : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {old next : InteractionState} {entry : ChildWorkAccount}
    {before : BernsteinLiveSampler strength maxBirth B η batch old}
    {after : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (prior : BernsteinLifetimeCost before callbackRate entry)
    (receipt : BernsteinDeletionReceipt old next callbackRate ticks)
    (sameStrategy : after.strategy = before.strategy) (sameTape : after.tape = before.tape)
    (startup : entry.startupWork ≤ birthRate*entry.creationRecords)
    (rate : ∀ j, updateBudget B batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1)),
    entry.deletionWork+ticks ≤ callbackRate*(3*virtualRate+1)*(entry.deletions+2) ∧
    Nonempty (BernsteinLifetimeCost after callbackRate
      {entry with deletions := entry.deletions+1,deletionWork := entry.deletionWork+ticks})) ∧
  (∀ {strength maxBirth callbackRate virtualRate birthRate ticks id baseRecords baseWork records work slot nextSlot : ℕ}
    {B : ResourceBounds} {η : ℝ} {batch : PieceBatch} {old next : InteractionState}
    {before : BernsteinLiveSampler strength maxBirth B η batch old}
    {after : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (accounts : SchedulerFrameAccounts birthRate (callbackRate*(3*virtualRate+1)) baseRecords baseWork records work nextSlot)
    (child : 2 ≤ slot) (allocated : slot < nextSlot)
    (receipt : BernsteinDeletionReceipt old next callbackRate ticks)
    (sameStrategy : after.strategy = before.strategy) (sameTape : after.tape = before.tape)
    (childRate : ∀ j, updateBudget B batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1)),
    let index := nextSlot-1-slot
    let entry := accounts.charge.accounts[index]'(accounts.allocated_index child allocated)
    BernsteinLifetimeCost before callbackRate entry →
    ∃ nextAccounts : SchedulerFrameAccounts birthRate (callbackRate*(3*virtualRate+1)) baseRecords baseWork
        (records+1) (work+ticks) nextSlot,
      Nonempty (BernsteinLifetimeCost after callbackRate
        {entry with deletions := entry.deletions+1,deletionWork := entry.deletionWork+ticks})) ∧
  (∀ {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    {accounts nextAccounts : List ChildWorkAccount}
    {strength maxBirth callbackRate : ℕ} {B : ResourceBounds} {η : ℝ}
    {Authorized : ℕ → Strategy → BucketTape → Prop}
    (prior : BernsteinLifetimeAccounts old accounts strength maxBirth callbackRate B η Authorized)
    (keep : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (entries : ∀ b ∈ after,
      nextAccounts[t.nr 59-1-next.slot b.start.key]? = accounts[s.nr 59-1-old.slot b.start.key]?),
    BernsteinLifetimeAccounts next nextAccounts strength maxBirth callbackRate B η Authorized) ∧
  (∀ {strength maxBirth callbackRate records startup : ℕ} {B : ResourceBounds} {η : ℝ}
    {b : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η b paused)
    (first : paused.outputs.length = 1),
    Nonempty (BernsteinLifetimeCost actual callbackRate ⟨records,0,startup,0⟩)) ∧
  (∀ {birthRate eraseRate baseRecords baseWork records work nextSlot ticks slot : ℕ}
    (prior : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork records work nextSlot)
    (child : 2 ≤ slot) (allocated : slot < nextSlot)
    (budget : let index := nextSlot-1-slot
      let account := prior.charge.accounts[index]'(prior.allocated_index child allocated)
      account.deletionWork+ticks ≤ eraseRate*(account.deletions+2)),
    let index := nextSlot-1-slot
    let all := prior.charge.accounts
    let account := all[index]'(prior.allocated_index child allocated)
    let after := (prior.erase_at child allocated budget).charge.accounts
    after[index]? = some {account with deletions := account.deletions+1, deletionWork := account.deletionWork+ticks} ∧
      ∀ i, i ≠ index → after[i]? = all[i]?)) ∧
  ((∀ {before middle after buffer : ArithmeticState}
    (floor : middle.nr 56 = before.nr 56)
    (rootAboveOutput : 3*before.nm 0 < metadataHead (atContext before 1))
    (rootNatural : 0 < buffer.nr 19) (rootReal : 0 < buffer.nr 20)
    (rootCells : ∀ i < before.nr 56,
      (i < metadataHead (atContext before 1) ∨ metadataHead (atContext before 1)+9 ≤ i) →
      (i < buffer.nr 19 ∨ buffer.nr 19+4 ≤ i) → i ≠ buffer.nr 20 →
      middle.nm i = before.nm i ∧ middle.rm i = before.rm i)
    (gateCells : ∀ i, 3*middle.nm 0 < i → i < middle.nr 56 →
      after.nm i = middle.nm i ∧ after.rm i = middle.rm i)
    (i : ℕ) (below : i < before.nr 56) (above : 3*before.nm 0 < i)
    (descriptor : i < metadataHead (atContext before 1) ∨ metadataHead (atContext before 1)+9 ≤ i)
    (natural : i < buffer.nr 19 ∨ buffer.nr 19+4 ≤ i)
    (real : i ≠ buffer.nr 20),
    after.nm i = before.nm i ∧ after.rm i = before.rm i) ∧
  (∀ {physicalFloor : ℕ} {rootBuffer : ArithmeticState} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState} {ledger : SchedulerLiveLedger regs batches s}
    (arena : BernsteinSamplerArena physicalFloor rootBuffer ledger)
    (a b : PieceBatch) (ha : a ∈ batches) (hb : b ∈ batches)
    (different : ledger.slot a.start.key ≠ ledger.slot b.start.key)
    {address : ℕ} (lo : arena.lower a.start.key ≤ address) (hi : address < arena.upper a.start.key),
    address < (ledger.buffers b.start.key).nr 19 ∨ (ledger.buffers b.start.key).nr 19+2 ≤ address) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {s : ArithmeticState} (ledger : SchedulerLiveLedger regs [] s),
    BernsteinSamplerGeometry child entry bits floor limit maxBirth η ledger) ∧
  (∀ {P resumePre resumePost decomposer child : OnlineProgram}
    {entry childEntry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s}
    (geometry : BernsteinSamplerGeometry child childEntry bits floor limit maxBirth η ledger)
    (b : PieceBatch) (member : b ∈ batches)
    (childLocation : childEntry = entry+schedulerBodyLength decomposer)
    (layout : P = resumePre++(resumeDispatchCode resumePre.length
      (schedulerReturnTargets entry decomposer child)).map .core++resumePost)
    (width : s.nr 2 = bits) (descriptor : s.nr 57 = 8*2^bits)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits),
    let data := ledger.buffers b.start.key
    let target := schedulerChildEntry childEntry child (ledger.paused b.start.key).machine.pc
    (∃ before after : List ℕ, P = resumePre++(resumeDispatchCode resumePre.length (before++target::after)).map .core++resumePost ∧
      (∀ addr ∈ before, addr < target) ∧ before.length ≤ (schedulerReturnTargets entry decomposer child).length) ∧
    (∃ old, ChildInputArrays data b.start.parent.length b.start.live.length η b.start.live old) ∧
    data.nr 54 = target ∧ data.nr 17+data.nr 21 ≤ data.nr 19 ∧
    ChildArray data.nm (data.nr 19+4) b.start.parent.length b.start.parent ∧
    data.nr 19+4+b.start.parent.length ≤ floor ∧ 3*(limit*maxBirth+1) < data.nr 19 ∧
    (∀ a ∈ batches, 3*(limit*maxBirth+1) < metadataHead (atContext s (ledger.slot a.start.key)) ∧
      metadataHead (atContext s (ledger.slot a.start.key))+9 ≤ data.nr 19)) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (buffer : next.buffers b.start.key = old.buffers b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key) (cursor : s.nr 58 ≤ t.nr 58),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth lower upper : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (descriptor : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot b.start.key))+i) =
        s.nm (metadataHead (atContext s (old.slot b.start.key))+i))
    (starts : ∀ j, 17 ≤ j → j ≤ 20 → lower ≤ (old.buffers b.start.key).nr j)
    (ends : ∀ j, 17 ≤ j → j ≤ 20 →
      (old.buffers b.start.key).nr j+(old.buffers b.start.key).nr (j+4) ≤ upper)
    (labelsEnd : (old.buffers b.start.key).nr 19+4+b.start.parent.length ≤ upper)
    (arrays : ∀ i, lower ≤ i → i < upper → t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth lower : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (floorAt : s.nr 56 = floor) (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (descriptor : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot b.start.key))+i) =
      s.nm (metadataHead (atContext s (old.slot b.start.key))+i))
    (starts : ∀ j, 17 ≤ j → j ≤ 20 → lower ≤ (old.buffers b.start.key).nr j)
    (arrays : ∀ i, lower ≤ i → i < s.nr 56 → t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (floorAt : s.nr 56 = floor) (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (metadataRoom : metadataHead (atContext s (old.slot b.start.key))+9 ≤ s.nr 56)
    (arrays : ∀ i < s.nr 56, t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) ∧
  (∀ {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    (a b : PieceBatch) (prior : a ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot a.start.key)
    (sameDescriptor : t.nr 57 = s.nr 57)
    (words : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot a.start.key))+i) =
      s.nm (metadataHead (atContext s (old.slot a.start.key))+i)),
    ∀ j, 17 ≤ j → j ≤ 24 → (next.buffers b.start.key).nr j = (old.buffers a.start.key).nr j)) ∧
  ((∀ (pre post : OnlineProgram) (publish erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let regs := Function.update (Function.update s.machine.nr 8 0) 50 0
    let machine := {s.machine with pc := publish,nr := regs}
    (onlineStep P n m 0 T ε G false S ω)^[4] s = {s with machine := machine,work := s.work+4}) ∧
  (∀ (P replayPre replayPost gatePre gatePost : OnlineProgram)
    (erase birth restore publish slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (replay : P = replayPre ++ (schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core ++ replayPost)
    (gate : P = gatePre ++ [.core (.natConst 8 1),.core (.natBranch 63 8 restore publish)] ++ gatePost)
    (pc : s.machine.pc = replayPre.length) (live : s.machine.halted = false)
    (running : s.done = false) (empty : s.machine.nr 60 = 0),
    let q := {s.machine with
      pc := if s.machine.nr 63 ≤ 1 then restore else publish
      nr := Function.update (Function.update s.machine.nr 50 0) 8 1}
    (bernsteinRoutedStep slots P n m T ε G S)^[6] (s,tapes) =
      ({s with machine := q,work := s.work+6},tapes)) ∧
  (∀ (P replayPre replayPost gatePre gatePost restorePre restorePost publishPre : OnlineProgram)
    (regs : List (Bool × ℕ)) (erase birth slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (batches : List PieceBatch) (root : ArithmeticState)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (pc : s.machine.pc = replayPre.length) (live : s.machine.halted = false)
    (running : s.done = false) (atEnd : s.machine.nr 60 = 0)
    (parked : (s.machine.nr 63 = 2 ∧ StoredChild regs (atContext s.machine 1) root) ∨
      (s.machine.nr 63 = 1 ∧ ∃ origin, StoredChild regs (atContext origin 1) root ∧
        SchedulerSavedInitialReport origin s.machine))
    (space : 3 ≤ 2^s.machine.nr 2)
    (outputBelowFloor : 3*s.machine.nm 0 < s.machine.nr 56)
    (metadataBelowFloor : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56),
    let step := bernsteinRoutedStep slots P n m T ε G S
    ∃ ticks, let t := step^[ticks] (s,tapes)
      t.1.machine.pc = publishPre.length ∧ t.1.machine.halted = false ∧ t.1.machine.nr 63 = 2 ∧
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧
      (∃ next : SchedulerLiveLedger regs batches t.1.machine, next.paused = ledger.paused ∧ next.slot = ledger.slot) ∧
      StoredChild regs (atContext t.1.machine 1) root ∧
      ticks = bernsteinReplayExitTicks s.machine ∧ SchedulerRootRestoreFrame s.machine t.1.machine) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P replayPre replayPost gatePre gatePost restorePre restorePost publishPre : OnlineProgram)
    (regs : List (Bool × ℕ)) (erase birth slots n m T maxBirth strength : ℕ)
    (ε C φ A : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (root : ArithmeticState)
    (pieces samplers : List PieceBatch) (ledger : SchedulerLiveLedger regs samplers s.machine)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (pc : s.machine.pc = replayPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (atEnd : s.machine.nr 60 = 0)
    (parked : (s.machine.nr 63 = 2 ∧ StoredChild regs (atContext s.machine 1) root) ∨
      (s.machine.nr 63 = 1 ∧ ∃ origin, StoredChild regs (atContext origin 1) root ∧
        SchedulerSavedInitialReport origin s.machine))
    (space : 3 ≤ 2^s.machine.nr 2)
    (outputBelowFloor : 3*s.machine.nm 0 < s.machine.nr 56)
    (metadataBelowFloor : ∀ b ∈ samplers, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56)
    (archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ledger tapes authority)
    (related : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (valid : ValidGraph n s.G) (capacity : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (size : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧ t.1.machine.nr 63 = 2 ∧
        StoredChild regs (atContext t.1.machine 1) root ∧
      ticks = bernsteinReplayExitTicks s.machine ∧
      SchedulerRootRestoreFrame s.machine t.1.machine ∧
        ∃ ready : BernsteinPublishReady publishPre (sampledRefreshProgram strength) regs C φ ε A B n m maxBirth t.1,
          ready.pieces = pieces ∧ ready.samplers = samplers ∧
          BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ready.ledger t.2 authority ∧
          ready.ledger.slot = ledger.slot ∧ ready.ledger.paused = ledger.paused)) ∧
  ((∀ {P : OnlineProgram} {C φ : ℝ} {n m T : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape root)
    (success : SuccessfulDecomposition P C φ n m T G strategy tape)
    (unit : ∀ i ≤ source.tick, UnweightedInput (interaction P n m 0 T φ G false strategy tape i).G),
    ∃ first : Snapshot, root.outputs.head? = some first ∧
      (first.work : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      (first.H.length : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      (root.work : ℝ)-first.work ≤ C*φ⁻¹^3*((root.outputs.length-1 : ℕ)+1)*logCapacity n^7 ∧
      (((root.outputs.drop 1).map fun frame => frame.H.length).sum : ℝ) ≤
        C*φ⁻¹^3*((root.outputs.length-1 : ℕ)+1)*logCapacity n^7) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape root)
    (base : UnweightedInput G) (first : root.outputs.length = 1),
    ∀ i ≤ source.tick, UnweightedInput (interaction P n m 0 T φ G false strategy tape i).G) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (b : PieceBatch) (member : b ∈ state.publication.samplers),
    s.machine.nr 59-1-state.publication.ledger.slot b.start.key < state.charge.accounts.length) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first nativeFirst : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (publication : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      first s unread authority)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape publication.root publication.pieces)
    (nativeOutput : publication.root.outputs = [nativeFirst]) (initialGraphUnit : UnweightedInput G)
    (work : s.work = first.work)
    (reached : ∃ time, (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full) = (s,unread))
    (memory : BernsteinReplayMemory false limit s.machine s.machine) (initialized : s.machine.nr 63 = 2)
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length),
    Nonempty (BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first first s unread authority)) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth limit strength rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s q : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    {root : InteractionState} {report : Snapshot} {edits : List PieceEdit}
    (reported : root.outputs = state.publication.root.outputs++[report])
    (decoded : decodeEdits report.H.length report.H = some edits)
    (unchanged : q.machine.nr 59 = s.machine.nr 59)
    (room : (root.outputs.map fun frame => frame.H.length).sum+2 ≤ limit),
    q.machine.nr 59+edits.countP PieceEdit.creates ≤ limit) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate birthRate eraseRate bits duration : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread future : Fin (slots+1) → BucketTape}
    {first prior current report : Snapshot} {s t : InteractionState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior s unread authority)
    (published : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      current t future authority)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape published.root published.pieces)
    (unit : ∀ i ≤ published.rootYield.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (nativeOutput : published.root.outputs = old.publication.root.outputs++[report])
    (outerOutput : t.outputs = s.outputs++[current])
    (execution : (bernsteinRoutedStep slots P n m T ε G S)^[duration] (s,unread) = (t,future))
    (memory : BernsteinReplayMemory false limit t.machine t.machine) (initialized : t.machine.nr 63 = 2)
    (allocated : t.machine.nr 59 ≤ s.machine.nr 59+report.H.length)
    {editCount retired nativeTicks rootTicks scanTicks childTicks spent : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum report.H.length childTicks (t.machine.nr 59))
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : published.root.work = old.publication.root.work+nativeTicks) (outerWork : t.work = s.work+spent)
    (bitPositive : 0 < bits) (edits : editCount ≤ report.H.length) (retire : retired ≤ report.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25))
    (work : spent ≤ rootTicks+(scanTicks+9)+childTicks),
    Nonempty (BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first current t future authority)) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (K sizeRate initRate workRate decompositionRate : ℝ) (initLog workLog : ℕ)
    (positive : 0 < ε) (small : ε ≤ 1) (nonnegative : 0 ≤ workRate)
    (rate : ((rootRate+adminRate+max birthRate (2*eraseRate) : ℕ) : ℝ) ≤ workRate*logCapacity m^workLog*ε⁻¹^4)
    (rows : (((state.publication.root.outputs.drop 1).map fun f => f.H.length).sum : ℝ) ≤
      decompositionRate*((s.outputs.length-1 : ℕ)+1)*logCapacity m^19)
    (native : ((state.publication.root.work-state.nativeFirst.work : ℕ) : ℝ) ≤
      decompositionRate*((s.outputs.length-1 : ℕ)+1)*logCapacity m^19),
    (s.work : ℝ)-first.work ≤ updateBudget
      (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog)
      m (s.outputs.length-1) ε) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (success : SuccessfulDecomposition decomposer C φ n m T G strategy tape)
    (κ : ℝ) (nle : n ≤ m) (sourceConstant : 0 ≤ C) (phi : 0 < φ) (κnonneg : 0 ≤ κ)
    (conductance : φ⁻¹ ≤ κ*logCapacity m^4),
    let j := s.outputs.length-1
    let bound := C*κ^3*((j : ℝ)+1)*logCapacity m^19
    (((state.publication.root.outputs.drop 1).map fun frame => frame.H.length).sum : ℝ) ≤ bound ∧
    ((state.publication.root.work-state.nativeFirst.work : ℕ) : ℝ) ≤ bound) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (success : SuccessfulDecomposition decomposer C φ n m T G strategy tape)
    (K κ sizeRate initRate workRate : ℝ) (initLog workLog : ℕ)
    (nle : n ≤ m) (sourceConstant : 0 ≤ C) (phi : 0 < φ) (κnonneg : 0 ≤ κ)
    (conductance : φ⁻¹ ≤ κ*logCapacity m^4) (positive : 0 < ε) (small : ε ≤ 1) (nonnegative : 0 ≤ workRate)
    (rate : ((rootRate+adminRate+max birthRate (2*eraseRate) : ℕ) : ℝ) ≤ workRate*logCapacity m^workLog*ε⁻¹^4),
    (s.work : ℝ)-first.work ≤ updateBudget
      (bernsteinResourceBounds C K sizeRate initRate workRate (C*κ^3) initLog workLog) m (s.outputs.length-1) ε)) ∧
  ((∀ {P : OnlineProgram} {slots decomposition piece resume n m T callback parked : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)} {history : History}
    (position : BernsteinCheckpointTime P slots n m T ε G S full (callback+1) (s,unread))
    (increase : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full callback).1.2 slot <
      childYieldCount history)
    (count : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (parked+(callback+1))).1.2 slot =
      childYieldCount history)
    (draws : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (parked+(callback+1))).2 slot =
      history.2.2.length)
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i)
    (noDelivery : ∀ i < parked,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉ schedulerLiveEntry slots resume slot),
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full
      slot history (parked+(callback+1))) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T callback elapsed : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History}
    (before : ∀ i < callback,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1 ∉
        schedulerPauseEvent decomposition piece)
    (whereAt : let q := ((bernsteinRoutedStep slots P n m T ε G S)^[callback]
      (({G := G} : InteractionState),full)).1
      q.machine.pc = decomposition ∨ q.machine.pc = piece)
    (who : (((bernsteinRoutedStep slots P n m T ε G S)^[callback]
      (({G := G} : InteractionState),full)).1.machine.nr 1) = slot.val)
    (first : childYieldCount history = 1)
    (after : let step := bernsteinRoutedStep slots P n m T ε G S
      let start := step^[callback+1] (({G := G} : InteractionState),full)
      ∀ i < elapsed, (step^[i] start).1 ∉ schedulerPauseEvent decomposition piece)
    (noDelivery : let step := bernsteinRoutedStep slots P n m T ε G S
      let start := step^[callback+1] (({G := G} : InteractionState),full)
      ∀ i < elapsed, (step^[i] start).1 ∉ schedulerLiveEntry slots resume slot)
    (draws : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (elapsed+(callback+1))).2 slot =
      history.2.2.length)
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i),
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history
      (elapsed+(callback+1))) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T mount returnAt ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (selected : Fin (slots+1))
    (setup : BernsteinQuiet P slots n m T ε G S start mount [decomposition,piece,resume])
    (ordered : mount ≤ returnAt) (within : returnAt ≤ ticks)
    (native : ∀ i, mount ≤ i → i < returnAt →
      schedulerActiveSlot slots ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1 = selected)
    (tail : BernsteinQuiet P slots n m T ε G S
      ((bernsteinRoutedStep slots P n m T ε G S)^[returnAt] start) (ticks-returnAt)
      [decomposition,piece,resume]),
    ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) →
        schedulerActiveSlot slots q = selected) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {after : InteractionState} {counts : Fin (slots+1) → ℕ}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (receipt : let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
      let seen := (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2
      counter^[ticks] (s,seen) = (after,counts)),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).2 = counts) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield),
    let current := interaction P n m 0 T ε G decremental strategy tape tick
    let paused := pausedYield P n m 0 T ε G decremental tape current
    ∀ i < paused.history.2.2.length, tape i = replayTape paused.history i) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (ticks : ℕ),
    let s := interaction P n m 0 T ε G decremental strategy tape ticks
    s.done = false → s.machine.halted = false → RecordedUpdatePrefix s.outputs.length s.history.1) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield),
    let native := interaction P n m 0 T ε G decremental strategy tape tick
    let parked := pausedYield P n m 0 T ε G decremental tape native
    childYieldCount parked.history = parked.outputs.length) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield)
    (one : (pausedYield P n m 0 T ε G decremental tape
      (interaction P n m 0 T ε G decremental strategy tape tick)).outputs.length = 1),
    childYieldCount (pausedYield P n m 0 T ε G decremental tape
      (interaction P n m 0 T ε G decremental strategy tape tick)).history = 1)) ∧
  ((∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {q : InteractionState} {unread : Fin (slots+1) → BucketTape} {forbidden : List ℕ}
    (ω : BucketTape)
    (draws : ((onlineStep P n m 0 T ε G false S ω)^[ticks] q).history.2.2 = q.history.2.2)
    (window : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc ∉ forbidden),
    BernsteinQuiet P slots n m T ε G S (q,unread) ticks forbidden) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q r : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine}
    {next : SchedulerLiveLedger regs after r.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (ω : BucketTape)
    (run : r = (onlineStep P n m 0 T ε G false S ω)^[ticks] q)
    (draws : r.history.2.2 = q.history.2.2)
    (allocation : q.machine.nr 59 ≤ r.machine.nr 59)
    (survivors : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (window : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc ∉
      [decomposition,piece,resume]),
    ∃ later : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r next unread,
      later.time = ticks+observed.time) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q r : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine}
    {next : SchedulerLiveLedger regs after r.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (ω : BucketTape)
    (run : r = (onlineStep P n m 0 T ε G false S ω)^[ticks] q)
    (draws : r.history.2.2 = q.history.2.2)
    (allocation : q.machine.nr 59 ≤ r.machine.nr 59)
    (survivors : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (window : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc ∉
      [decomposition,piece,resume]),
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r next unread)) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q r : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine} {next : SchedulerLiveLedger regs after r.machine}
    {root : Fin (slots+1)} {history : History}
    (observed : BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full q old unread root history)
    (ω : BucketTape)
    (run : r = (onlineStep P n m 0 T ε G false S ω)^[ticks] q)
    (draws : r.history.2.2 = q.history.2.2)
    (allocation : q.machine.nr 59 ≤ r.machine.nr 59)
    (survive : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (window : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc ∉
      [decomposition,piece,resume]),
    BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full r next unread root history) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {q : InteractionState}
    {ledger : SchedulerLiveLedger regs [] q.machine}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (q,unread))
    (fresh : ∀ slot : Fin (slots+1), q.machine.nr 59 ≤ slot.val →
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot ([],[],[]) time),
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q ledger unread)) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)}
    (ledger : SchedulerLiveLedger regs []
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine)
    (allocated : 2 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine.nr 59)
    (rootOnly : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → q.machine.nr 1 ≤ 1),
    let state := (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)
    ∃ initial : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full state.1 ledger state.2,
      initial.time = time) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)}
    (ledger : SchedulerLiveLedger regs []
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine)
    (allocated : 2 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine.nr 59)
    (rootOnly : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → q.machine.nr 1 ≤ 1),
    let state := (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full state.1 ledger state.2)) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (selected : Fin (slots+1))
    (next : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survivors : ∀ b ∈ after, next.slot b.start.key ≠ selected.val →
      ∃ a ∈ before, next.slot b.start.key = old.slot a.start.key ∧
        (next.paused b.start.key).history = (old.paused a.start.key).history)
    (updated : ∀ b ∈ after, next.slot b.start.key = selected.val →
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full selected
        (next.paused b.start.key).history (ticks+observed.time))
    (allocation : q.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59)
    (allocated : selected.val <
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59)
    (onlySelected : ∀ i < ticks,
      let q' := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (q,unread)).1
      (q' ∈ schedulerPauseEvent decomposition piece ∨ q' ∈ schedulerDrawStates P ∨
        q' ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q')) →
        schedulerActiveSlot slots q' = selected),
    let r := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    ∃ later : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r.1 next r.2,
      later.time = ticks+observed.time) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (selected : Fin (slots+1))
    (next : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survivors : ∀ b ∈ after, next.slot b.start.key ≠ selected.val →
      ∃ a ∈ before, next.slot b.start.key = old.slot a.start.key ∧
        (next.paused b.start.key).history = (old.paused a.start.key).history)
    (updated : ∀ b ∈ after, next.slot b.start.key = selected.val →
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full selected
        (next.paused b.start.key).history (ticks+observed.time))
    (allocation : q.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59)
    (allocated : selected.val <
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59)
    (onlySelected : ∀ i < ticks,
      let q' := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (q,unread)).1
      (q' ∈ schedulerPauseEvent decomposition piece ∨ q' ∈ schedulerDrawStates P ∨
        q' ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q')) →
        schedulerActiveSlot slots q' = selected),
    let r := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r.1 next r.2)) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs batches q.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (root : Fin (slots+1)) (rootSlot : root.val = 1)
    (next : SchedulerLiveLedger regs batches
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survive : ∀ b ∈ batches, next.slot b.start.key = old.slot b.start.key ∧
      (next.paused b.start.key).history = (old.paused b.start.key).history)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59 =
      q.machine.nr 59)
    (rootAllocated : 1 < q.machine.nr 59)
    (onlyRoot : ∀ i < ticks,
      let q' := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (q,unread)).1
      (q' ∈ schedulerPauseEvent decomposition piece ∨ q' ∈ schedulerDrawStates P ∨
        q' ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q')) →
        schedulerActiveSlot slots q' = root),
    let r := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r.1 next r.2))) ∧
  ((∀ (P pre post child : OnlineProgram)
    (regs : List (Bool × ℕ)) (resume slots n m T maxBirth : ℕ) (C φ ε A : ℝ)
    (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (pieces samplers : List PieceBatch)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (ledger : SchedulerLiveLedger regs samplers s.machine)
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (ηnonneg : 0 ≤ ε*φ^5/(2*C^2))
    (valid : ValidGraph n s.G) (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (latest : ∀ b ∈ samplers, Nonempty (ChildCheckpoint child B maxBirth (ε*φ^5/(2*C^2)) b.checkpoint
      (readOutput (ledger.paused b.start.key).machine)))
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels),
    let frame : Snapshot := ⟨s.G,readOutput s.machine,s.work+1⟩
    let x := bernsteinRoutedStep slots P n m T ε G S (s,tapes)
    x.1.outputs = s.outputs ++ [frame] ∧ x.1.work = s.work+1 ∧ x.2 = tapes ∧
      Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
      x.1.machine = {s.machine with pc := pre.length+1} ∧
      (x.1.done = false → deliver n m 0 false s.G x.1.message = some x.1.G)) ∧
  (∀ {P pre post child : OnlineProgram} {regs : List (Bool × ℕ)}
    {C φ ε A : ℝ} {B : ResourceBounds} {n m resume maxBirth slots T : ℕ}
    {G : Graph} {S : Strategy} {s : InteractionState} {tapes : Fin (slots+1) → BucketTape}
    (ω : BucketTape) (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (ready : BernsteinPublishReady pre child regs C φ ε A B n m maxBirth s),
    let frame := publicationSnapshot s
    let next := bernsteinRoutedStep slots P n m T ε G S (s,tapes)
    next.1.outputs = s.outputs++[frame] ∧ next.2 = tapes ∧
      BernsteinAfterPublication pre n m frame next.1 ∧ Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
      next.1.machine = {s.machine with pc := pre.length+1} ∧ next.1.work = s.work+1)) ∧
  ((∀ {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {time ticks : ℕ}
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (phase : ∀ i < ticks,
      let step := bernsteinRoutedStep slots P n m T ε G S
      let q := (step^[i] (step^[time] (({G := G} : InteractionState),full))).1
      q ∉ schedulerLiveEntry slots entry slot ∧ (q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot)),
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time)) ∧
  (∀ {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {time ticks : ℕ}
    {s : InteractionState} (ω : BucketTape)
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (position : (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full) = (s,unread))
    (noDraw : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (coordinator : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc ≠ entry),
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time)) ∧
  (∀ (pre post : OnlineProgram) (code : List ArithmeticInstruction)
    (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate pre.length .halt++code))^[ticks] s.machine).halted = false),
    let P := pre++code.map .core++post
    let step := bernsteinRoutedStep slots P n m T ε G S
    (step^[ticks] (s,unread)).2 = unread ∧
      (∀ i < ticks, let q := (step^[i] (s,unread)).1
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length)) ∧
  (∀ {P pre post : OnlineProgram} {code : List ArithmeticInstruction}
    {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {s : InteractionState}
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (position : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread))
    (layout : P = pre++code.map .core++post)
    (window : ∀ i < ticks, let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length)
    (outside : entry < pre.length ∨ pre.length+code.length ≤ entry),
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time)) ∧
  (∀ {pre post : OnlineProgram} {code : List ArithmeticInstruction}
    {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {s : InteractionState}
    (ω : BucketTape)
    (prior : BernsteinUnusedSlot (pre++code.map .core++post) slots entry n m T ε G S full slot time)
    (position : (bernsteinRoutedStep slots (pre++code.map .core++post) n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread))
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate pre.length .halt++code))^[ticks] s.machine).halted = false)
    (outside : entry < pre.length ∨ pre.length+code.length ≤ entry),
    BernsteinUnusedSlot (pre++code.map .core++post) slots entry n m T ε G S full slot (ticks+time)) ∧
  (∀ {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {time : ℕ}
    (before : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      q.machine.pc = entry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 < slot.val),
    BernsteinUnusedSlot P slots entry n m T ε G S full slot time) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)}
    (unused : BernsteinUnusedSlot P slots entry n m T ε G S full slot time),
    ((bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full)).2 slot = full slot) ∧
  (∀ {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape},
    BernsteinReplayReach P slots entry n m T ε G S full 0 {G := G} full) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let next := step^[ticks] (s,unread)
    s.machine.nr 59 ≤ next.1.machine.nr 59 →
    (∀ i < ticks, let q := (step^[i] (s,unread)).1
      q.machine.pc = entry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 < next.1.machine.nr 59) →
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) next.1 next.2) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {slot : Fin (slots+1)}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (fresh : s.machine.nr 59 ≤ slot.val),
    unread slot = full slot) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let next := step^[ticks] (s,unread)
    s.machine.nr 59 ≤ next.1.machine.nr 59 →
    (∀ i < ticks, let q := (step^[i] (s,unread)).1
      q.machine.pc ≠ entry ∧ ∃ instruction : ArithmeticInstruction,
        P[q.machine.pc]? = some (.core instruction)) →
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) next.1 next.2) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (history : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (allocation : s.machine.nr 59 ≤ ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.nr 59)
    (visits : ∀ i < ticks, let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      q.machine.pc = entry →
        q.machine.nr 1 < ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.nr 59),
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time)
      ((onlineStep P n m 0 T ε G false S ω)^[ticks] s) unread) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {ω : BucketTape}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread),
    let run := onlineStep P n m 0 T ε G false S ω
    let next := run^[ticks] s
    next.history.2.2 = s.history.2.2 → s.machine.nr 59 ≤ next.machine.nr 59 →
    (∀ i < ticks, ((run^[i] s).machine.pc) ≠ entry) →
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) next unread) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    («protected» : entry ∈ forbidden)
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) t.1 t.2)) ∧
  ((∀ {P : OnlineProgram} {slots decomposition piece resume n m T time ticks childN childM : ℕ}
    {ε η : ℝ} {G childGraph : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    {slot : Fin (slots+1)} {history : History} {message : EncodedUpdate}
    (anchor : Bernstein59ResumeAnchor P slots decomposition piece resume n m T ε G S full
      slot history time ticks s unread) (ω : BucketTape)
    (shape : message.1.length = 2 ∧ message.2 = [] ∨ message.1.length = 4 ∧ message.2.length = 1),
    let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    t.machine.pc = resume → t.done = false → t.machine.halted = false →
    t.machine.nr 1 = slot.val → ChildInputArrays t.machine childN childM η childGraph message →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full slot history = message) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time ticks callback : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History} {s : InteractionState}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i)
    (increase : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full callback).1.2 slot <
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 slot)
    (earlier : ∀ i, callback < i → i < time →
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full i).1.1 ∉ schedulerLiveEntry slots resume slot)
    (ordinal : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 slot =
      childYieldCount history)
    (consumed : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2 slot ≤
      history.2.2.length)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume]),
    Bernstein59ResumeAnchor P slots decomposition piece resume n m T ε G S full slot history time ticks s unread) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T callback parkedTicks deliveryTicks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History} {start : InteractionState}
    (atCallback : BernsteinCheckpointTime P slots n m T ε G S full (callback+1) (start,unread))
    (parked : ∀ j < parkedTicks,
      ((bernsteinRoutedStep slots P n m T ε G S)^[j] (start,unread)).1 ∉ schedulerLiveEntry slots resume slot)
    (increment : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full callback).1.2 slot <
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (callback+1)).1.2 slot)
    (ordinal : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (callback+1)).1.2 slot =
      childYieldCount history)
    (sameOrdinal : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full
        (parkedTicks+(callback+1))).1.2 slot =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (callback+1)).1.2 slot)
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let beforeDelivery := step^[parkedTicks] (start,unread)
    let time := parkedTicks+(callback+1)
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2 slot ≤ history.2.2.length →
    BernsteinQuiet P slots n m T ε G S beforeDelivery deliveryTicks [decomposition,piece,resume] →
    Bernstein59ResumeAnchor P slots decomposition piece resume n m T ε G S full
      slot history time deliveryTicks beforeDelivery.1 beforeDelivery.2) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History} {s : InteractionState}
    (observed : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (delivery : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume]),
    Bernstein59ResumeAnchor P slots decomposition piece resume n m T ε G S full slot history time ticks s unread) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε φ : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {root : Fin (slots+1)} {history : History} {s : InteractionState}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {ledger : SchedulerLiveLedger regs batches s.machine} {message : EncodedUpdate}
    (observed : BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full
      s ledger unread root history)
    (ω : BucketTape)
    (delivery : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume])
    (shape : message.1.length = 2 ∧ message.2 = [] ∨ message.1.length = 4 ∧ message.2.length = 1),
    let arrived := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    arrived.machine.pc = resume → arrived.done = false → arrived.machine.halted = false →
    arrived.machine.nr 1 = root.val → ChildInputArrays arrived.machine n m φ G message →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full root history = message) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε η : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {ledger : SchedulerLiveLedger regs batches s.machine} {message : EncodedUpdate}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full s ledger unread)
    (b : PieceBatch) (member : b ∈ batches)
    (slot : Fin (slots+1)) (chosen : slot.val = ledger.slot b.start.key)
    (ω : BucketTape)
    (delivery : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume])
    (shape : message.1.length = 2 ∧ message.2 = [] ∨ message.1.length = 4 ∧ message.2.length = 1),
    let arrived := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    arrived.machine.pc = resume → arrived.done = false → arrived.machine.halted = false →
    arrived.machine.nr 1 = slot.val →
    ChildInputArrays arrived.machine b.start.parent.length b.start.live.length η b.start.live message →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full
      slot (ledger.paused b.start.key).history = message) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T : ℕ}
    {ε : ℝ} {G : Graph} {S strategy : Strategy} {full : Fin (slots+1) → BucketTape}
    {slot : ℕ} {tape : BucketTape} {history : History} {message : EncodedUpdate}
    (authorized : bernsteinSamplerAuthority P slots decomposition piece resume n m T ε G S full slot strategy tape)
    (observed : ∀ fit : slot < slots+1,
      schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full ⟨slot,fit⟩ history = message),
    strategy history = message) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks lower upper : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState}
    {unread : Fin (slots+1) → BucketTape} {«protected» : List ℕ}
    (ω : BucketTape)
    (history : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (inside : ∀ i < ticks,
      let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc
      lower ≤ pc ∧ pc < upper)
    (outside : ∀ pc ∈ «protected», pc < lower ∨ upper ≤ pc),
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks «protected»)) ∧
  ((∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs batches q.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (root : Fin (slots+1)) (history : History)
    (parkedRoot : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full
      root history observed.time)
    (next : SchedulerLiveLedger regs batches
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survive : ∀ b ∈ batches, next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59 =
      q.machine.nr 59)
    (quiet : BernsteinQuiet P slots n m T ε G S (q,unread) ticks [decomposition,piece,resume]),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    ∃ handoff : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full t.1 next t.2,
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full root history handoff.time) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs batches q.machine} {root : Fin (slots+1)} {history : History}
    (before : BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full
      q old unread root history)
    (next : SchedulerLiveLedger regs batches
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survive : ∀ b ∈ batches, next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59 =
      q.machine.nr 59)
    (quiet : BernsteinQuiet P slots n m T ε G S (q,unread) ticks [decomposition,piece,resume]),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full t.1 next t.2 root history) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine} {root : Fin (slots+1)} {history : History}
    (observed : BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full
      q old unread root history)
    (next : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (matching : BernsteinLedgerPublicationMatch old next)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59 =
      q.machine.nr 59)
    (quiet : BernsteinQuiet P slots n m T ε G S (q,unread) ticks [decomposition,piece,resume]),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full t.1 next t.2 root history) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P pre post decomposer : OnlineProgram} {regs : List (Bool × ℕ)}
    {entry resume slots n m T maxBirth strength : ℕ} {ε C φ A : ℝ} {B : ResourceBounds}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {unread : Fin (slots+1) → BucketTape} (ω : BucketTape)
    (ready : BernsteinPublishReady pre (sampledRefreshProgram strength) regs C φ ε A B n m maxBirth s)
    (layout : P = pre++schedulerPublishCode pre.length resume regs++post)
    (positive : 0 ≤ ε*φ^5/(2*C^2))
    (rootBuffers : BernsteinRootBuffers decomposer entry regs n m φ G s.machine root.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (sameGraph : root.G = s.G) (oneFrame : root.outputs.length = s.outputs.length+1)
    (archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ready.ledger unread authority),
    let next := bernsteinRoutedStep slots P n m T ε G S (s,unread)
    ∃ carried : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      (publicationSnapshot s) next.1 next.2 authority,
      carried.root = root ∧ carried.pieces = ready.pieces ∧ carried.samplers = ready.samplers ∧
      carried.rootYield.tick = rootYield.tick ∧ carried.rootBuffers.buffer.nr = rootBuffers.buffer.nr ∧
      carried.ledger.slot = ready.ledger.slot ∧ carried.ledger.paused = ready.ledger.paused)) ∧
  ((∀ {P : OnlineProgram} {slots decomposition piece n m T time mount callback lo hi ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)}
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread))
    (visit : SchedulerPrivateVisit (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi slot.val ticks)
    (rootOutside : decomposition < lo ∨ hi ≤ decomposition) (pieceOutside : piece < lo ∨ hi ≤ piece)
    (callbackAt : callback = decomposition ∨ callback = piece),
    let monitored i := bernsteinMonitorAt P slots decomposition piece n m T ε G S full i
    let before := (monitored (mount+time)).1.2
    (monitored (visit.index+1+time)).1.2 = Function.update before slot (before slot+1)) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (slot : Fin (slots+1))
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi slot.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback,resume])
    (rootBefore : decomposition < callback) (nativeBefore : hi ≤ resume) (returnBefore : endAt ≤ resume)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (nativeContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = slot.val),
    let state i := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
    (∀ i < ticks, (state i ∈ schedulerPauseEvent decomposition callback ∨
      state i ∈ schedulerDrawStates P ∨ state i ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots (state i))) →
      schedulerActiveSlot slots (state i) = slot) ∧
    (∀ i < ticks, (state i).machine.pc ≠ resume)) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (selected : Fin (slots+1))
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi selected.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback])
    (delivery : ∀ i < mount,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      q.machine.pc = resume → q.machine.nr 1 = selected.val)
    (rootBefore : decomposition < callback) (nativeBefore : hi ≤ resume) (returnBefore : endAt ≤ resume)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (nativeContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = selected.val),
    ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition callback ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → schedulerActiveSlot slots q = selected) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {regs : List (Bool × ℕ)} {before after : List PieceBatch}
    {prior : SchedulerLiveLedger regs before s.machine} {root selected : Fin (slots+1)} {history : History}
    (children : BernsteinLedgerObservation P slots decomposition callback resume n m T ε G S full s prior unread)
    (parked : BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
      root history children.time)
    (different : root ≠ selected)
    (returned : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine)
    (retained : ∀ b ∈ after, returned.slot b.start.key ≠ selected.val → ∃ a ∈ before,
      returned.slot b.start.key = prior.slot a.start.key ∧
        (returned.paused b.start.key).history = (prior.paused a.start.key).history)
    (updated : ∀ b ∈ after, returned.slot b.start.key = selected.val →
        BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
          selected (returned.paused b.start.key).history (ticks+children.time))
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (active : selected.val <
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (scope : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition callback ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → schedulerActiveSlot slots q = selected),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinPublicObservations P slots decomposition callback resume n m T ε G S full
      t.1 returned t.2 root history) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T strength maxBirth : ℕ}
    {ε η : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : ArithmeticState} {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {ledger : SchedulerLiveLedger regs batches s}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ledger unread
      (some (bernsteinSamplerAuthority P slots decomposition callback resume n m T ε G S full)))
    (b : PieceBatch) (member : b ∈ batches) (chosen : Fin (slots+1))
    (atSlot : ledger.slot b.start.key = chosen.val),
    childYieldCount (ledger.paused b.start.key).history = (ledger.paused b.start.key).outputs.length ∧
      ∀ i < (ledger.paused b.start.key).history.2.2.length,
        full chosen i = replayTape (ledger.paused b.start.key).history i) ∧
  (∀ {P lead tail child : OnlineProgram} {slots callback n m T mount selected ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (layout : P = compiledSchedulerChild lead callback child tail)
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1)
      mount callback lead.length (schedulerChildEntry lead.length child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots P n m T ε G S)^[mount] start).1.machine.nr 1 = selected),
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1.machine.nr 1 = selected)) := by sorry

end AdaptiveRefresh.Main.Reduction

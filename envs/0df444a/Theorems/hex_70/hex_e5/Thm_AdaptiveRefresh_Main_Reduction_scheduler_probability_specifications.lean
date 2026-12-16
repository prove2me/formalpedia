-- Prove2me | Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_probability_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T16:18:24.627555+00:00
-- url     : https://prove2.me/theorems/70e52283-3102-528b-b2b5-6f7600ad50c5
-- title:
--   Scheduler failure probability from decomposer and sampler guarantees
-- statement:
--   The decomposer and each activated sampler satisfy their conditional failure bounds. The bounds combine over the scheduler’s finite slot set.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch
import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints
import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
import Definitions.hex_6c.hex_02.Def_AdaptiveRefresh_Main_RAMExecutionBounds
import Definitions.hex_11.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerStateObservation
import Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
import Definitions.hex_a6.hex_85.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseTimeline

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
open scoped ENNReal
open MeasureTheory Classical
open MeasureTheory Filter Classical
open scoped Topology
attribute [local instance] AdaptiveRefresh.Main.Reduction.schedulerInteractionSpace
open MeasureTheory VehicleRoutingSurvey.Routing Classical
open MeasureTheory VehicleRoutingSurvey.Routing Classical AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_probability_specifications :
  ((∀ {P : OnlineProgram} {slots n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {a b : ℕ} {forbidden : List ℕ}
    (first : BernsteinQuiet P slots n m T ε G S start a forbidden)
    (second : BernsteinQuiet P slots n m T ε G S
      ((bernsteinRoutedStep slots P n m T ε G S)^[a] start) b forbidden),
    BernsteinQuiet P slots n m T ε G S start (a+b) forbidden) ∧
  (∀ (pre code post : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (ticks : ℕ) (forbidden : List ℕ)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨ pre.length+code.length ≤ pc),
    let guarded := onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    let P := pre++code++post
    endpoint.done = false → endpoint.machine.halted = false → endpoint.history.2.2 = s.history.2.2 →
      BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread) = (endpoint,unread)) ∧
  (∀ (P : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (ω : BucketTape) (s : InteractionState) (unread : Fin (slots+1) → BucketTape) (ticks : ℕ)
    (closed : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.history.2.2 = s.history.2.2),
    ∀ i ≤ ticks,
      (bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread) =
      ((onlineStep P n m 0 T ε G false S ω)^[i] s,unread)) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden),
    ∀ i < ticks, ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1 ∉ schedulerDrawStates P) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden) (ω : BucketTape),
    ∀ i ≤ ticks, (bernsteinRoutedStep slots P n m T ε G S)^[i] start =
      ((onlineStep P n m 0 T ε G false S ω)^[i] start.1,start.2)) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden) (ω : BucketTape),
    ((onlineStep P n m 0 T ε G false S ω)^[ticks] start.1).history.2.2 = start.1.history.2.2) ∧
  (∀ {P : OnlineProgram} {slots n m T atTime ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s next : BernsteinRoutedState slots}
    (prior : BernsteinCheckpointTime P slots n m T ε G S full atTime s)
    (steps : (bernsteinRoutedStep slots P n m T ε G S)^[ticks] s = next),
    BernsteinCheckpointTime P slots n m T ε G S full (ticks+atTime) next) ∧
  (∀ {P : OnlineProgram} {slots n m T atTime : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s : BernsteinRoutedState slots}
    (exit : BernsteinCheckpointTime P slots n m T ε G S full atTime s) (leave : ℕ),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let before := step^[leave] s
    BernsteinCheckpointTime P slots n m T ε G S full (leave+atTime+1) (step before))) ∧
  ((∀ (K n m T : ℕ) (η c : ℝ) (G : Graph) (S : Strategy)
    (hK : 1 ≤ K) (hη : 0 < η) (hu : η < 1 / 2) (hg : ValidGraph n G)
    (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1) (hS : Measurable S),
    ∃ S' : Strategy, Measurable S' ∧ ∀ Q : Graph → Graph → Prop,
      (∀ live H, H.Perm live → Q live H) →
      (∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H') →
      continuousTapeLaw
        (Successful (RAMImplementation.sampledRefreshProgram K)
          (RAMImplementation.sampledTransferBounds K c) n m 0 T η G true S Q)ᶜ ≤
        continuousTapeLaw (budgetReferenceGood K n m T η G S' Q)ᶜ +
          ENNReal.ofReal (budgetFailureHalf m c)) ∧
  (∀ (K h : ℕ) (hK : 1 ≤ K) (c : ℝ) (hc : 0 ≤ c)
    (referenceAccuracy : ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^h → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T η G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m c))
    (n globalM T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (pos : 0 < η) (small : η < 1/2) (valid : ValidGraph n G) (unit : UnweightedInput G)
    (horizon : T ≤ (n+G.length+2)^h) (hS : Measurable S),
    let b := capacityBits (max 2 globalM)
    let strength := K*b^2
    let B := RAMImplementation.sampledTransferBounds strength ((b : ℝ)*c)
    successLowerBound globalM c ≤ continuousTapeLaw
      {ω | AdditiveChildSuccess (RAMImplementation.sampledRefreshProgram strength) B n G.length T η G S ω}) ∧
  (∀ (K d : ℕ) (c : ℝ),
    ∃ Csize Cwork : ℝ, 0 < Csize ∧ 0 < Cwork ∧
      ∀ n globalM birthM j : ℕ, max 2 birthM ≤ (max 2 globalM)^d →
        ∀ η : ℝ, 0 < η →
        let b := capacityBits (max 2 globalM)
        let B := RAMImplementation.sampledTransferBounds (K*b^2) ((b : ℝ)*c)
        sizeBudget B n birthM η ≤ Csize*n*logCapacity globalM^4*η⁻¹^2 ∧
        initBudget B n birthM η ≤ Cwork*(n+birthM+1)*logCapacity globalM^8*η⁻¹^4 ∧
        updateBudget B birthM j η ≤ Cwork*(j+1)*logCapacity globalM^8*η⁻¹^4)) ∧
  ((∀ {State : Type*} {k : ℕ} (draw : Set State)
    (advance : State → ℝ → State) (select : State → Fin (k+1)) (tapes : Fin (k+1) → BucketTape)
    (state : State) (seen : Fin (k+1) → ℕ) (ticks : ℕ),
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let q := (routedReadStep draw select advance tapes)^[ticks] (state,seen)
    (routed^[ticks]) (state,unreadActivationTapes tapes seen) =
      (q.1,unreadActivationTapes tapes q.2)) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let actual := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let u := monitor^[ticks] ((s,yields),seen)
    (u.1.1,u.2) = actual^[ticks] (s,seen)) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun q => popActivationTape (schedulerActiveSlot slots q))
    let q := monitor^[ticks] ((s,yields),seen)
    routed^[ticks] (s,unreadActivationTapes tapes seen) = (q.1.1,unreadActivationTapes tapes q.2)) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let u i := monitor^[i] ((s,yields),seen)
    let visits := (List.range ticks).countP fun i => @decide
      ((u i).1.1 ∈ schedulerPauseEvent decomposition piece ∧ schedulerActiveSlot slots (u i).1.1 = slot)
      (Classical.propDecidable _)
    (u ticks).1.2 slot = yields slot+visits) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)) (ticks : ℕ)
    (visit : Option ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let actual := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    (∀ i < ticks, let q := (actual^[i] (s,seen)).1
      (q ∈ schedulerPauseEvent decomposition piece ∧ schedulerActiveSlot slots q = slot) ↔ visit = some i) →
    ((monitor^[ticks] ((s,yields),seen)).1.2 slot) =
      yields slot+(if ∃ i < ticks, visit = some i then 1 else 0)) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) full
    (∀ i < ticks, let q := (routed^[i] (s,unreadActivationTapes full seen)).1
      q.machine.pc ≠ decomposition ∧ q.machine.pc ≠ piece) →
    (monitor^[ticks] ((s,yields),seen)).1.2 = yields) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (initial : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    Monotone (fun time => ((monitor^[time]) ((initial,yields),seen)).1.2 slot)) ∧
  (∀ (slots decomposition piece resume : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (callback delivery boundary : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let state time := monitor^[time] ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
    (state callback).1.2 slot < (state boundary).1.2 slot →
    (∀ i, callback < i → i < delivery → (state i).1.1 ∉ schedulerLiveEntry slots resume slot) →
    ∀ i < delivery, (state i).1.1 ∈ schedulerLiveEntry slots resume slot →
      (state i).1.2 slot ≠ (state boundary).1.2 slot)) ∧
  ((∀ {State Slot : Type*} [DecidableEq Slot]
    (draw : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (old new : Slot → ℕ → ℝ) (s : State × (Slot → ℕ)) (k : ℕ),
    (∀ j i, i < ((routedReadStep draw select advance old)^[k] s).2 j → old j i = new j i) →
    (routedReadStep draw select advance new)^[k] s = (routedReadStep draw select advance old)^[k] s) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (ticks : ℕ) (slot : Slot) (fresh : ((routedReadStep draw select advance tapes)^[ticks] start).2 slot = 0)
    (replacement : ℕ → ℝ),
    (routedReadStep draw select advance (Function.update tapes slot replacement))^[ticks] start =
      (routedReadStep draw select advance tapes)^[ticks] start) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] {α : Type*} [MeasurableSpace α]
    [MeasurableSpace State] [MeasurableSpace Slot] [Countable Slot]
    [MeasurableSingletonClass Slot]
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ slot i, Measurable (fun x => tapes x slot i))
    (start : α → State × (Slot → ℕ)) (hStart : Measurable start) (t : ℕ),
    Measurable (fun x => (routedTapeStep select advance (tapes x))^[t] (start x))) ∧
  (∀ {α State Slot : Type*} [MeasurableSpace α] [MeasurableSpace State]
    [MeasurableSpace Slot] [DecidableEq Slot] [Countable Slot] [MeasurableSingletonClass Slot]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ slot i, Measurable (fun x => tapes x slot i))
    (start : α → State × (Slot → ℕ)) (hStart : Measurable start) (k : ℕ),
    Measurable (fun x => (routedReadStep draw select advance (tapes x))^[k] (start x))) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] {α : Type*} [MeasurableSpace α]
    [MeasurableSpace State] [MeasurableSpace Slot]
    [Countable Slot] [MeasurableSingletonClass Slot]
    (draw arrivals : Set State) (hDraw : MeasurableSet draw) (hArrival : MeasurableSet arrivals)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (start : State × (Slot → ℕ)) (hist : α → History) (hHist : Measurable hist)
    (slot : Slot) (available : History → ℕ) (hAvailable : Measurable available)
    (ordinal : State → ℕ) (hOrdinal : Measurable ordinal)
    (payload : State → EncodedUpdate) (hPayload : Measurable payload),
    Measurable (fun x => replayedChildResponse draw arrivals select advance (tapes x)
      start slot available ordinal payload (hist x))) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] [MeasurableSpace State] [MeasurableSpace Slot]
    [Countable Slot] [MeasurableSingletonClass Slot]
    (draw arrivals : Set State) (hDraw : MeasurableSet draw) (hArrival : MeasurableSet arrivals)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (available : History → ℕ) (hAvailable : Measurable available)
    (ordinal : State → ℕ) (hOrdinal : Measurable ordinal)
    (payload : State → EncodedUpdate) (hPayload : Measurable payload),
    Measurable (replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload)) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw arrivals : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot)
    (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (h : History) (msg : EncodedUpdate) (through : ℕ)
    (visible : ∀ i < available h, tapes slot i = replayTape h i)
    (hit : let q := (routedReadStep draw select advance tapes)^[through] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)
    (determined : ∀ k ≤ through, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals → ordinal q.1 = childYieldCount h → payload q.1 = msg),
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload h = msg) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw arrivals : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot)
    (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (h : History) (msg : EncodedUpdate)
    (visible : ∀ i < available h, tapes slot i = replayTape h i)
    (hit : ∃ k, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)
    (determined : ∀ k, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals → ordinal q.1 = childYieldCount h → payload q.1 = msg),
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload h = msg) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw arrivals : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (replacement : ℕ → ℝ),
    replayedChildResponse draw arrivals select advance (Function.update tapes slot replacement)
      start slot available ordinal payload =
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot),
    Monotone (fun i => ((routedReadStep draw select advance tapes)^[i] start).2 slot)) ∧
  (Measurable (fun h : History => h.2.2.length)) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (isHit : α → History → ℕ → Prop) (hist : α → History)
    (meas : ∀ k, MeasurableSet {x | isHit x (hist x) k}),
    Measurable (fun x => replayIndex (isHit x) (hist x)))) ∧
  ((∀ (P : OnlineProgram),
    MeasurableSet (schedulerDrawStates P)) ∧
  (∀ (slots : ℕ),
    Measurable (schedulerActiveSlot slots)) ∧
  (Measurable schedulerEncodedMessage) ∧
  (∀ {s : InteractionState} {n m : ℕ} {η : ℝ}
    {G : Graph} {msg : EncodedUpdate} (arrays : ChildInputArrays s.machine n m η G msg)
    (shape : msg.1.length = 2 ∧ msg.2 = [] ∨ msg.1.length = 4 ∧ msg.2.length = 1),
    schedulerEncodedMessage s = msg) ∧
  (∀ (slots entry : ℕ) (slot : Fin (slots+1)),
    MeasurableSet (schedulerLiveEntry slots entry slot)) ∧
  (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (history : History) (msg : EncodedUpdate)
    (through : ℕ)
    (observed : ∀ i < history.2.2.length, tapes slot i = replayTape history i),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let run := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let state k := run^[k] ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
    (state through).1.1 ∈ schedulerLiveEntry slots resume slot →
    (state through).1.2 slot = childYieldCount history → (state through).2 slot ≤ history.2.2.length →
    (∀ k ≤ through, (state k).1.1 ∈ schedulerLiveEntry slots resume slot →
      (state k).1.2 slot = childYieldCount history → schedulerEncodedMessage (state k).1.1 = msg) →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot history = msg) ∧
  (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (history : History) (msg : EncodedUpdate)
    (observed : ∀ i < history.2.2.length, tapes slot i = replayTape history i)
    (hit : ∃ k,
      let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let state := (routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
        (monitorScheduler slots decomposition piece advance) tapes)^[k]
        ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
      state.1.1 ∈ schedulerLiveEntry slots resume slot ∧ state.1.2 slot = childYieldCount history ∧
        state.2 slot ≤ history.2.2.length)
    (same : ∀ k,
      let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let state := (routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
        (monitorScheduler slots decomposition piece advance) tapes)^[k]
        ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
      state.1.1 ∈ schedulerLiveEntry slots resume slot → state.1.2 slot = childYieldCount history →
        schedulerEncodedMessage state.1.1 = msg),
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot history = msg) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : α → Fin (slots+1) → BucketTape) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (slot : Fin (slots+1)) (hist : α → History) (hHist : Measurable hist),
    Measurable (fun x => schedulerInducedStrategy slots decomposition piece resume P n m T ε G S
      (tapes x) slot (hist x))) ∧
  (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)),
    Measurable (schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot)) ∧
  (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (replacement : BucketTape),
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S
      (Function.update tapes slot replacement) slot =
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot)) ∧
  ((∀ {Slot State : Type*} [DecidableEq Slot] (draw birth : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (start : State × (Slot → ℕ))
    (tapes : Slot → ℕ → ℝ) (slot : Slot) (replacement : ℕ → ℝ),
    routedBirthState draw birth select advance start (Function.update tapes slot replacement) slot =
    routedBirthState draw birth select advance start tapes slot) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] {α : Type*} [MeasurableSpace α] [MeasurableSpace State]
    [MeasurableSpace Slot] [Countable Slot] [MeasurableSingletonClass Slot]
    (draw birth : Set State) (drawMeas : MeasurableSet draw) (birthMeas : MeasurableSet birth)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (start : State × (Slot → ℕ)) (tapes : α → Slot → ℕ → ℝ)
    (hTape : ∀ j i, Measurable (fun x => tapes x j i)) (slot : Slot),
    Measurable (fun x => routedBirthState draw birth select advance start (tapes x) slot)) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw birth : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (start : State × (Slot → ℕ))
    (tapes : Slot → ℕ → ℝ) (slot : Slot) (k : ℕ)
    (found : ((routedReadStep draw select advance tapes)^[k] start).1 ∈ birth)
    (first : ∀ i < k, ((routedReadStep draw select advance tapes)^[i] start).1 ∉ birth)
    (fresh : ((routedReadStep draw select advance tapes)^[k] start).2 slot = 0),
    routedBirthState draw birth select advance start tapes slot =
      (true,((routedReadStep draw select advance tapes)^[k] start).1)) ∧
  (∀ (slots entry n m T : ℕ) (P : OnlineProgram)
    (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (ticks : ℕ) (mounted : InteractionState),
    let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
    let run k := (routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes)^[k]
      (({G := G} : InteractionState),fun _ => 0)
    (run ticks).1 = mounted → mounted ∈ schedulerLiveEntry slots entry slot →
    (∀ i < ticks, (run i).1 ∉ schedulerLiveEntry slots entry slot) → (run ticks).2 slot = 0 →
    schedulerFirstBirth slots entry P n m T ε G S tapes slot = (true,mounted)) ∧
  (∀ (slots entry : ℕ) (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (hS : Measurable S) (slot : Fin (slots+1)),
    Measurable (fun tapes => schedulerFirstBirth slots entry P n m T ε G S tapes slot)) ∧
  (∀ (slots entry : ℕ) (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1))
    (replacement : BucketTape),
    schedulerFirstBirth slots entry P n m T ε G S (Function.update tapes slot replacement) slot =
    schedulerFirstBirth slots entry P n m T ε G S tapes slot) ∧
  (∀ {P : OnlineProgram} {slots entry n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1))
    (earlier : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),tapes)).1
      q ∉ schedulerLiveEntry slots entry slot ∧ (q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot))
    (live : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks]
      (({G := G} : InteractionState),tapes)).1 ∈ schedulerLiveEntry slots entry slot),
    schedulerFirstBirth slots entry P n m T ε G S tapes slot =
      (true,((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (({G := G} : InteractionState),tapes)).1))) ∧
  ((∀ {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (C φ : ℝ) (n m T : ℕ) (G : Graph) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i)),
    MeasurableSet {x | SuccessfulDecomposition P C φ n m T G (S x) (ω x)}) ∧
  (∀ (P : OnlineProgram) (C φ : ℝ) (n m T : ℕ)
    (G : Graph) (S : Strategy) (hS : Measurable S),
    MeasurableSet {ω | SuccessfulDecomposition P C φ n m T G S ω}) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1))
    (P : OnlineProgram) (C φ c : ℝ) (n m T : ℕ) (G : Graph)
    (family : (Fin (slots+1) → BucketTape) → Strategy)
    (joint : Measurable (fun p : (Fin (slots+1) → BucketTape) × History => family p.1 p.2))
    (unchanged : ∀ tapes replacement, family (Function.update tapes slot replacement) = family tapes)
    (guarantee : ∀ S, Measurable S → successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition P C φ n m T G S ω}),
    activationTapeLaw (slots+1) {tapes | ¬ SuccessfulDecomposition P C φ n m T G (family tapes) (tapes slot)} ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-c))) ∧
  (∀ {slots : ℕ} (root : Fin (slots+1))
    (program decomposer : OnlineProgram) (decompCallback pieceCallback resume n m T : ℕ)
    (ε C φ c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (guarantee : ∀ A, Measurable A → successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition decomposer C φ n m T G A ω}),
    let A tapes := schedulerInducedStrategy slots decompCallback pieceCallback resume program n m T ε G S tapes root
    activationTapeLaw (slots+1) {tapes | ¬ SuccessfulDecomposition decomposer C φ n m T G (A tapes) (tapes root)} ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-c)))) ∧
  ((∀ {s : InteractionState} {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate}
    (ready : ChildInputArrays s.machine n m η G msg),
    schedulerBirthWords s = initialNatInput n m G) ∧
  (Measurable schedulerBirthWords) ∧
  (∀ {s : InteractionState} {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate}
    (ready : ChildInputArrays s.machine n m η G msg) (unit : UnweightedInput G),
    (schedulerBirthWords s).headD 0 = n ∧ schedulerBirthGraph (schedulerBirthWords s) = G) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1)) (K globalM : ℕ)
    (confidence η : ℝ) (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ)
    (response : (Fin (slots+1) → BucketTape) → Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (n m : ℕ) (G : Graph) (input : ChildInputArrays s.machine n m η G ([],[]))
    (seen : birth tapes = (true,schedulerBirthWords s)) (valid : ValidGraph n G) (unit : UnweightedInput G)
    (good : tapes ∉ schedulerBirthFailure slot K globalM confidence η birth response),
    let bits := capacityBits (max 2 globalM)
    let strength := K*bits^2
    Successful (sampledRefreshProgram strength) (sampledTransferBounds strength ((bits : ℝ)*confidence))
      n G.length 0 G.length η G true (response tapes)
      (fun live output => opNorm (laplacian n output-laplacian n live) ≤ η*initialMaxDegree n G) (tapes slot)) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1)) (K globalM : ℕ)
    (confidence η : ℝ) (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ) (birthMeas : Measurable birth)
    (response : (Fin (slots+1) → BucketTape) → Strategy)
    (responseMeas : Measurable (fun p : (Fin (slots+1) → BucketTape) × History => response p.1 p.2)),
    MeasurableSet (schedulerBirthFailure slot K globalM confidence η birth response)) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1))
    (K globalM : ℕ) (strength : 1 ≤ K) (confidence η : ℝ)
    (hc : 0 ≤ confidence) (pos : 0 < η) (small : η < 1/2)
    (referenceAccuracy : ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
      0 < ε → ε < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^1 → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T ε G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ ε * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m confidence))
    (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ)
    (birthStable : ∀ tapes replacement, birth (Function.update tapes slot replacement) = birth tapes)
    (response : (Fin (slots+1) → BucketTape) → Strategy)
    (responseMeas : ∀ tapes, Measurable (response tapes))
    (responseStable : ∀ tapes replacement, response (Function.update tapes slot replacement) = response tapes),
    ∀ rest, continuousTapeLaw {tape | (separateActivationTape slot).symm (tape,rest) ∈
      schedulerBirthFailure slot K globalM confidence η birth response} ≤
      ENNReal.ofReal (((max 2 globalM : ℕ) : ℝ)^(-confidence))) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1))
    (P : OnlineProgram) (entry decompCallback pieceCallback resume K n m T : ℕ)
    (ε confidence η : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (strength : 1 ≤ K) (hc : 0 ≤ confidence) (pos : 0 < η) (small : η < 1/2)
    (referenceAccuracy : ∀ (cn cm cT : ℕ) (δ : ℝ) (H : Graph) (A : Strategy),
      0 < δ → δ < 1/2 → ValidGraph cn H → H.length ≤ cm → UnweightedInput H →
      cT ≤ (cn+cm+2)^1 → Measurable A →
      continuousTapeLaw (budgetReferenceGood K cn cm cT δ H A (fun live output =>
        opNorm (laplacian cn output - laplacian cn live) ≤ δ * initialMaxDegree cn H))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf cm confidence)),
    let birth tapes := let observed := schedulerFirstBirth slots entry P n m T ε G S tapes slot
      (observed.1,schedulerBirthWords observed.2)
    let response tapes := schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes slot
    let failure := schedulerBirthFailure slot K m confidence η birth response
    MeasurableSet failure ∧ (∀ rest,
      continuousTapeLaw {tape | (separateActivationTape slot).symm (tape,rest) ∈ failure} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-confidence)))) ∧
  (∀ (slots entry decompCallback pieceCallback resume K n m T : ℕ)
    (P : OnlineProgram) (ε confidence η : ℝ) (G : Graph) (S : Strategy) (slot : Fin (slots+1))
    (tapes : Fin (slots+1) → BucketTape) (mounted : InteractionState) (labels : ℕ) (birth : Graph)
    (first : schedulerFirstBirth slots entry P n m T ε G S tapes slot = (true,mounted))
    (input : ChildInputArrays mounted.machine labels birth.length η birth ([],[]))
    (valid : ValidGraph labels birth) (unit : UnweightedInput birth)
    (good : tapes ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P ε confidence η G S slot),
    let bits := capacityBits (max 2 m)
    let strength := K*bits^2
    Successful (sampledRefreshProgram strength) (sampledTransferBounds strength ((bits : ℝ)*confidence))
      labels birth.length 0 birth.length η birth true
      (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes slot)
      (fun live output => opNorm (laplacian labels output-laplacian labels live) ≤ η*initialMaxDegree labels birth)
      (tapes slot))) ∧
  (∀ (P decomposer : OnlineProgram) (B : ResourceBounds)
    (slots exponent entry decompCallback pieceCallback resume K n m T : ℕ) (root : Fin (slots+1))
    (ε c C φ η A : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (activation : slots+1 ≤ (max 2 m)^exponent) (strength : 1 ≤ K) (hc : 0 ≤ c)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hη : 0 < η) (small : η < 1/2) (hA : 0 ≤ A)
    (size : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε)
    (guarantee : ∀ D, Measurable D → successLowerBound m (c+1) ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition decomposer C φ n m T G D ω})
    (referenceAccuracy : ∀ (cn cm cT : ℕ) (δ : ℝ) (H : Graph) (D : Strategy),
      0 < δ → δ < 1/2 → ValidGraph cn H → H.length ≤ cm → UnweightedInput H →
      cT ≤ (cn+cm+2)^1 → Measurable D →
      continuousTapeLaw (budgetReferenceGood K cn cm cT δ H D (fun live output =>
        opNorm (laplacian cn output-laplacian cn live) ≤ δ*initialMaxDegree cn H))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf cm (c+1+(exponent : ℝ))))
    (path : ∀ tapes, (∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) →
      SuccessfulDecomposition decomposer C φ n m T G
        (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes root) (tapes root) →
      (∀ slot, tapes ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P
        ε (c+1+(exponent : ℝ)) η G S slot) →
      Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)),
    Nonempty (BernsteinScheduledRun P B n m T ε c G S)) := by sorry

end AdaptiveRefresh.Main.Reduction

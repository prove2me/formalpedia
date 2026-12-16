-- Prove2me | Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_draw_law_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T01:05:42.223684+00:00
-- url     : https://prove2.me/theorems/8d26cc6d-4dca-5884-976d-acb35334538f
-- title:
--   Transfer between independent activation tapes and the RAM tape
-- statement:
--   The conceptual activation tapes and the physical tape give the same law for persistent state events. Separate confidence bounds for the decomposer and all activated pieces yield the required success probability. The tape replay lemmas connect the route to the physical instruction trace and show that deterministic segments preserve every unread stream.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_af.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_draw_law_specifications :
  (∀ (k : ℕ),
    ∀ᵐ tapes ∂activationTapeLaw k, ∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) ∧
  (∀ {State : Type*} {k : ℕ}
    (draw : Set State) (advance : State → ℝ → State) (select : State → Fin (k+1))
    (state : State) (tapes : Fin (k+1) → BucketTape) (j : Fin (k+1)) (ticks : ℕ),
    let single := optionalSchedulerDraw draw advance
      (fun (_ : State) (stream : BucketTape) => (stream 0,shiftBucketTape stream))
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    (∀ i < ticks, let s := ((single^[i]) (state,tapes j)).1
      s ∈ draw → select s = j) →
    (routed^[ticks]) (state,tapes) =
      (((single^[ticks]) (state,tapes j)).1,Function.update tapes j ((single^[ticks]) (state,tapes j)).2)) ∧
  (∀ {State Tape : Type*}
    [MeasurableSpace State] [MeasurableSpace Tape]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] (ν : Measure Tape) [IsProbabilityMeasure ν]
    (pop : State → Tape → ℝ × Tape) (hPop : Measurable (Function.uncurry pop))
    (hSplit : ∀ ρ : Measure State, IsFiniteMeasure ρ →
      MeasurePreserving (fun p : State × Tape => (p.1,pop p.1 p.2))
        (ρ.prod ν) (ρ.prod (bucketUniform.prod ν))),
    MeasurePreserving (optionalSchedulerDraw draw advance pop) (μ.prod ν)
      ((nextStateLaw advance (μ.restrict draw) +
        (μ.restrict drawᶜ).map (fun s => advance s 0)).prod ν)) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (start : InteractionState) (ticks : ℕ),
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let pop (_ : InteractionState) (tape : BucketTape) := (tape 0,fun i => tape (i+1))
    let s := (onlineStep P n m b T ε G dec S ω)^[ticks] start
    (optionalSchedulerDraw (schedulerDrawStates P) advance pop)^[ticks]
      (start,fun i => ω (start.history.2.2.length+i)) = (s,fun i => ω (s.history.2.2.length+i))) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (ticks : ℕ),
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let pop (_ : InteractionState) (tape : BucketTape) := (tape 0,fun i => tape (i+1))
    let s := interaction P n m b T ε G dec S ω ticks
    (optionalSchedulerDraw (schedulerDrawStates P) advance pop)^[ticks]
      ({G := G},ω) = (s,fun i => ω (s.history.2.2.length+i))) ∧
  (∀ {k : ℕ} {State : Type*} [MeasurableSpace State]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (select : State → Fin (k+1)) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] (event : Set State) (hEvent : MeasurableSet event)
    (absorb : ∀ s ∈ event, ∀ x, advance s x ∈ event),
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let single := optionalSchedulerDraw draw advance (fun _ tape => (tape 0,shiftBucketTape tape))
    (μ.prod (activationTapeLaw (k+1))) (⋃ t : ℕ, {p | (routed^[t] p).1 ∈ event}) =
      (μ.prod continuousTapeLaw) (⋃ t : ℕ, {p | (single^[t] p).1 ∈ event})) ∧
  (∀ {k m d : ℕ} (c : ℝ)
    (slots : k+1 ≤ (max 2 m)^d)
    (badDecomp good : Set (Fin (k+1) → BucketTape)) (badChild : Fin (k+1) → Set (Fin (k+1) → BucketTape))
    (meas : ∀ j, MeasurableSet (badChild j))
    (decomposer : activationTapeLaw (k+1) badDecomp ≤ ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-(c+1))))
    (children : ∀ j, ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape,rest) ∈ badChild j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-((c+1)+(d : ℝ)))))
    (covers : goodᶜ ⊆ badDecomp ∪ ⋃ j, badChild j),
    ENNReal.ofReal (1-((max 2 m : ℕ) : ℝ)^(-c)) ≤ activationTapeLaw (k+1) good) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    Monotone (fun ticks =>
      ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length)) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ),
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length ≤ s.history.2.2.length+ticks) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length = s.history.2.2.length),
    ∀ i < ticks, (onlineStep P n m b T ε G dec S ω)^[i] s ∉ schedulerDrawStates P) ∧
  (∀ (outer child : ℕ → ℝ) (start index i : ℕ),
    schedulerSegmentTape outer child start index (start+i) = child (index+i)) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (outer child : ℕ → ℝ) (s : InteractionState) (index ticks : ℕ),
    let start := s.history.2.2.length
    let tape := schedulerSegmentTape outer child start index
    let run := onlineStep P n m b T ε G dec S
    let finish := ((run tape)^[ticks] s).history.2.2.length
    (∀ i, start+i < finish → outer (start+i) = child (index+i)) →
      (run outer)^[ticks] s = (run tape)^[ticks] s) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (stream : tapes (schedulerActiveSlot slots s) = fun i => ω (s.history.2.2.length+i))
    (only : ∀ i < ticks,
      let u := (onlineStep P n m b T ε G dec S ω)^[i] s
      u ∈ schedulerDrawStates P → u.machine.nr 1 = s.machine.nr 1),
    let advance u x := onlineStep P n m b T ε G dec S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := (onlineStep P n m b T ε G dec S ω)^[ticks] s
    (routed^[ticks]) (s,tapes) =
      (t,Function.update tapes (schedulerActiveSlot slots s) (fun i => ω (t.history.2.2.length+i)))) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (s : InteractionState) (ω τ : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2.length = s.history.2.2.length),
    (onlineStep P n m 0 T ε G false S τ)^[ticks] s = (onlineStep P n m 0 T ε G false S ω)^[ticks] s) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ticks : ℕ) (t : InteractionState)
    (run : ∀ ω, (onlineStep P n m 0 T ε G false S ω)^[ticks] s = t)
    (transcript : t.history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = (t,tapes)) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes)) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {s : InteractionState} {tapes : Fin (slots+1) → BucketTape} (slot : Fin (slots+1))
    (unused : ∀ i < ticks, let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,tapes)).1
      q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot),
    ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)).2 slot = tapes slot) := by sorry

end AdaptiveRefresh.Main.Reduction

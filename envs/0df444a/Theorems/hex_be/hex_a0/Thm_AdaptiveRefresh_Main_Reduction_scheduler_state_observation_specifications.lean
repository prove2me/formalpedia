-- Prove2me | Theorems.hex_be.hex_a0.Thm_AdaptiveRefresh_Main_Reduction_scheduler_state_observation_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_state_observation_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T01:10:42.104142+00:00
-- url     : https://prove2.me/theorems/bea058f9-af4f-5a2c-b96e-9ef3d2d71373
-- title:
--   Measurability of scheduler steps and finite runs with output frames
-- statement:
--   A scheduler step preserves measurability for families of strategies and tapes, including every output coordinate. Therefore every finite run is measurable.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_11.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerStateObservation

set_option autoImplicit false
open MeasureTheory VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

attribute [local instance] schedulerInteractionSpace

theorem scheduler_state_observation_specifications :
  (∀ {α : Type*} [MeasurableSpace α] (q : α → ArithmeticState) (hq : MeasurableRAM q),
    Measurable (fun x => readOutput (q x))) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    let t := onlineStep P n m b T ε G dec S ω s
    t.outputs = if s.outputs.length < t.outputs.length then
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] else s.outputs) ∧
  (∀ {α : Type*} [MeasurableSpace α] (s : α → InteractionState),
    Measurable s ↔ MeasurableOnlineState s ∧ ∀ i, Measurable (fun x => observedFrame (s x) i)) ∧
  (MeasurableOnlineState (id : InteractionState → InteractionState)) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i))
    (s : α → InteractionState) (hs : Measurable s),
    Measurable (fun p => onlineStep P n m b T ε G dec (S p) (ω p) (s p))) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S),
    Measurable (fun p : InteractionState × ℝ => onlineStep P n m b T ε G dec S (fun _ => p.2) p.1)) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i)) (k : ℕ),
    Measurable (fun p => interaction P n m b T ε G dec (S p) (ω p) k)) := by sorry

end AdaptiveRefresh.Main.Reduction

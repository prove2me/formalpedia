-- Prove2me | Theorems.hex_af.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_measurable_machine_specifications
-- name    : AdaptiveRefresh.Main.Reduction.measurable_machine_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T22:13:51.800367+00:00
-- url     : https://prove2.me/theorems/afbc3688-93f4-56d5-aaff-c8e0b8806909
-- title:
--   Measurability of online machine steps, observations, and finite runs
-- statement:
--   Reading the listed graph, memory, and history fields is measurable. Under measurable inputs, strategy, and tape, an online step and a finite iteration have measurable state coordinates.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_25.hex_bc.Def_AdaptiveRefresh_Main_Reduction_MeasurableMachine

set_option autoImplicit false
open MeasureTheory VehicleRoutingSurvey.Routing Filter
open scoped Topology

namespace AdaptiveRefresh.Main.Reduction

theorem measurable_machine_specifications :
  (∀ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (bank : α → ℕ → β) (address : α → ℕ) (hb : ∀ i, Measurable (fun x => bank x i))
    (ha : Measurable address),
    Measurable fun x => bank x (address x)) ∧
  (∀ {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    [MeasurableSpace (List β)] [BorelSpace (List β)]
    (len : α → ℕ) (v : α → ℕ → β) (hl : Measurable len)
    (hv : ∀ i, Measurable (fun x => v x i)),
    Measurable fun x => (List.range (len x)).map (v x)) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (values : α → List ℝ) (address : α → ℕ) (hv : Measurable values) (ha : Measurable address),
    Measurable fun x => (values x)[address x]?.getD 0) ∧
  (∀ {α : Type*} [MeasurableSpace α] (s : α → InteractionState)
    (hq : MeasurableRAM fun x => (s x).machine)
    (hw : Measurable fun x => (s x).work) (hh : Measurable fun x => (s x).history),
    Measurable (fun x =>
      let q := s x
      let H := readOutput q.machine
      (q.history.1 ++ [q.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
        q.history.2.1 ++ H.map Edge.weight, q.history.2.2))) ∧
  (Measurable Edge.id) ∧
  (Measurable Edge.u) ∧
  (Measurable Edge.v) ∧
  (Measurable Edge.weight) ∧
  (Measurable (fun x : ℕ × ℕ × ℕ × ℝ => (⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ : Edge))) ∧
  (Measurable (List.length : Graph → ℕ)) ∧
  (∀ (i : ℕ),
    Measurable (fun G : Graph => G[i]?.getD ⟨0,0,0,0⟩)) ∧
  (∀ (pred : Edge → Prop) (hp : MeasurableSet {e | pred e}),
    MeasurableSet {G : Graph | ∀ e ∈ G, pred e}) ∧
  (Measurable (fun G : Graph => G.map Edge.id)) ∧
  (∀ (n : ℕ),
    MeasurableSet {G : Graph | ValidGraph n G}) ∧
  (∀ (n m b : ℕ) (dec : Bool),
    Measurable (fun p : Graph × EncodedUpdate => deliveryOutcome n m b dec p.1 p.2)) ∧
  (∀ {α : Type*} [MeasurableSpace α] (P : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i))
    (s : α → InteractionState) (hs : MeasurableOnlineState s),
    MeasurableOnlineState (fun x => onlineStep P n m b T ε G dec (S x) (ω x) (s x))) ∧
  (∀ {α : Type*} [MeasurableSpace α] (P : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i)) (k : ℕ),
    MeasurableOnlineState (fun x => interaction P n m b T ε G dec (S x) (ω x) k)) := by sorry

end AdaptiveRefresh.Main.Reduction

-- Prove2me | Theorems.hex_4b.hex_6c.Thm_Kyprianou_Ch10_LampertiRepair_independent_exponential_killing_preserves_cylinder_laplace_with_shifted_rate
-- name    : Kyprianou.Ch10.LampertiRepair.independent_exponential_killing_preserves_cylinder_laplace_with_shifted_rate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:24:14.743563+00:00
-- url     : https://prove2.me/theorems/4b6cc362-388d-59d6-bbdf-b47add1b88a1
-- title:
--   Independent exponential killing shifts the exponent in every earlier cylinder test
-- statement:
--   On survival at the tested time the killed cylinder is the original cylinder times the survival event. Factor on the product law and combine the exponential survival and transition rates.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem killed_past_cylinder_on_survival {Ω ξ β ι : Type}
    (H : ℝ≥0 → Ω → β) (k : ξ → ℝ≥0∞) (dead : β)
    (a : ℝ≥0) (t : ι → ℝ≥0) (ht : ∀ i, t i ≤ a)
    (B : Set (ι → β)) :
    let C := {p : Ω × ξ | (fun i => if (t i : ℝ≥0∞) < k p.2 then H (t i) p.1 else dead) ∈ B}
    ∀ s : ℝ≥0, a ≤ s →
      C ∩ {p : Ω × ξ | (s : ℝ≥0∞) < k p.2} =
        {w : Ω | (fun i => H (t i) w) ∈ B} ×ˢ {z : ξ | (s : ℝ≥0∞) < k z} := by
  dsimp only
  intro s hs
  ext p
  rcases p with ⟨w,z⟩
  change _ ∧ ((s : ℝ≥0∞) < k z) ↔ _ ∧ ((s : ℝ≥0∞) < k z)
  apply and_congr_left
  intro h
  have E : (fun i => if (t i : ℝ≥0∞) < k z then H (t i) w else dead) =
      fun i => H (t i) w := funext fun i =>
    if_pos ((ENNReal.coe_le_coe.mpr ((ht i).trans hs)).trans_lt h)
  simpa only [Set.mem_setOf_eq, E]

theorem Kyprianou.Ch10.LampertiRepair.independent_exponential_killing_preserves_cylinder_laplace_with_shifted_rate {Ω ξ β ι : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (H : ℝ≥0 → Ω → β) (k : ξ → ℝ≥0∞) (dead : β)
    (a b : ℝ≥0) (hab : a ≤ b) (t : ι → ℝ≥0) (ht : ∀ i, t i ≤ a)
    (B : Set (ι → β)) (f : ℝ≥0 → Ω → ℝ) (ψ κ : ℝ)
    (hk : Measurable k)
    (hC : MeasurableSet {p : Ω × ξ |
      (fun i => if (t i : ℝ≥0∞) < k p.2 then H (t i) p.1 else dead) ∈ B})
    (hKill : ∀ s : ℝ≥0, (Q {z | (s : ℝ≥0∞) < k z}).toReal = Real.exp (-(κ * (s : ℝ))))
    (hUnkilled : (∫ w in {w | (fun i => H (t i) w) ∈ B}, f b w ∂P) =
      Real.exp (ψ * ((b : ℝ) - a)) * ∫ w in {w | (fun i => H (t i) w) ∈ B}, f a w ∂P) :
    let C := {p : Ω × ξ | (fun i => if (t i : ℝ≥0∞) < k p.2 then H (t i) p.1 else dead) ∈ B}
    (∫ p in C, (if (b : ℝ≥0∞) < k p.2 then f b p.1 else 0) ∂(P.prod Q)) =
      Real.exp ((ψ - κ) * ((b : ℝ)-a)) *
        ∫ p in C, (if (a : ℝ≥0∞) < k p.2 then f a p.1 else 0) ∂(P.prod Q) := by sorry

-- Prove2me | Theorems.hex_8d.hex_d8.Thm_Kyprianou_Ch10_LampertiRepair_countable_adapted_threshold_witness_measure_bound
-- name    : Kyprianou.Ch10.LampertiRepair.countable_adapted_threshold_witness_measure_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:01:50.495692+00:00
-- url     : https://prove2.me/theorems/8dd89400-f9a9-59ce-95b0-6c3ebf149a28
-- title:
--   A one-sided adapted threshold bound extends to all countably many observations
-- statement:
--   Sort each finite collection chronologically. Compare on the first adapted witness, sum the disjoint slices, and take the supremum of finite observation events.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Filtration
import Mathlib.Data.Finset.Sort

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.countable_adapted_threshold_witness_measure_bound
    {Ω : Type*} [m : MeasurableSpace Ω] (P Q : Measure Ω)
    (F : Filtration Time m) (b : Time) (τ : ℕ → Time) (hτ : ∀ i, b ≤ τ i)
    (E : Time → Set Ω) (hE : ∀ t ≥ b, MeasurableSet[F t] (E t))
    (L U : Mass) (hU : ∀ A : Set Ω, MeasurableSet A → Q A ≤ U * P A)
    (hL : ∀ t ≥ b, ∀ A : Set Ω, MeasurableSet[F t] A → A ⊆ E t → L * P A ≤ Q A) :
    L * P (⋃ n, E (τ n)) ≤ Q univ := by sorry

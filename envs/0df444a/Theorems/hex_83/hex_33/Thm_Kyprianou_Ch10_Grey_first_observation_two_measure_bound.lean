-- Prove2me | Theorems.hex_83.hex_33.Thm_Kyprianou_Ch10_Grey_first_observation_two_measure_bound
-- name    : Kyprianou.Ch10.Grey.first_observation_two_measure_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:05:38.606476+00:00
-- url     : https://prove2.me/theorems/83335dd0-42c5-55c5-9eeb-3b99f01c2d47
-- title:
--   First observations transfer bounds between two measures
-- statement:
--   Partition a finite union by its first observation and extend the disjoint bound to all countably many observations.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.Finset.Max

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem Kyprianou.Ch10.Grey.first_observation_two_measure_bound {Ω ι : Type*} [m : MeasurableSpace Ω] [LinearOrder ι] [Countable ι]
    (P Q : Measure Ω) (past : ι → MeasurableSpace Ω) (hp : Monotone past)
    (hm : ∀ i, past i ≤ m) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet[past i] (A i))
    (K : ℝ≥0∞)
    (h : ∀ i (B : Set Ω), MeasurableSet[past i] B → B ⊆ A i → Q B ≤ K * P B) :
    Q (⋃ i, A i) ≤ K * P (⋃ i, A i) := by sorry

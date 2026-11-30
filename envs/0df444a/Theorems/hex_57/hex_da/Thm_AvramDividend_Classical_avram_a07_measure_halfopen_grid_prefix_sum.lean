-- Prove2me | Theorems.hex_57.hex_da.Thm_AvramDividend_Classical_avram_a07_measure_halfopen_grid_prefix_sum
-- name    : AvramDividend.Classical.avram_a07_measure_halfopen_grid_prefix_sum
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:38:57.696378+00:00
-- url     : https://prove2.me/theorems/57daedf5-529b-5a62-9cab-9154f42dd4c1
-- title:
--   Measure of a half-open time-grid prefix equals the sum of cell masses
-- statement:
--   Measure of a half-open time-grid prefix equals the sum of cell masses. This is used to compare all finite-dimensional evaluations of the intrinsic jump measure with an independently constructed PRM using a common finite rectangle partition.
-- source:
--   Finite partition of time-mark rectangles for the same-space Lévy jump-measure law.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Interval.Set.Disjoint
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_a07_measure_halfopen_grid_prefix_sum
    {E : Type*} [MeasurableSpace E] (μ : Measure (ℝ × E))
    (a : ℕ → ℝ≥0) (ha : Monotone a) (B : Set E) (hB : MeasurableSet B)
    (k : ℕ) :
    μ (Ioc (a 0 : ℝ) (a k : ℝ) ×ˢ B) =
      ∑ i ∈ Finset.range k, μ (Ioc (a i : ℝ) (a (i+1) : ℝ) ×ˢ B) := by sorry

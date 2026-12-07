-- Prove2me | Theorems.hex_80.hex_34.Thm_Kyprianou_Ch10_LampertiRepair_first_history_witness_measure_bounds
-- name    : Kyprianou.Ch10.LampertiRepair.first_history_witness_measure_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:26:02.860354+00:00
-- url     : https://prove2.me/theorems/8034ff85-f7e9-5e61-ab75-26b2e63e1e73
-- title:
--   Bounds on adapted event slices extend over the first observed witness
-- statement:
--   Separate the observations by the index of the first witness. Each slice still belongs to the actual history at its index. Add the proved comparison for those disjoint measurable slices.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Finset.Max

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.first_history_witness_measure_bounds
    {Ω : Type*} [m : MeasurableSpace Ω] {N : ℕ}
    (P Q : Measure Ω) (F : Filtration (Fin N) m)
    (E : Fin N → Set Ω) (hE : ∀ i, MeasurableSet[F i] (E i))
    (L U : ℝ≥0∞)
    (hBound : ∀ (i : Fin N) (A : Set Ω), MeasurableSet[F i] A → A ⊆ E i →
      L * P A ≤ Q A ∧ Q A ≤ U * P A) :
    L * P (⋃ i, E i) ≤ Q (⋃ i, E i) ∧ Q (⋃ i, E i) ≤ U * P (⋃ i, E i) := by sorry

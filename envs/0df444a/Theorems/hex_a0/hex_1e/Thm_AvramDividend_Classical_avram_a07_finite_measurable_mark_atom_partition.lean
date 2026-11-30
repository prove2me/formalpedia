-- Prove2me | Theorems.hex_a0.hex_1e.Thm_AvramDividend_Classical_avram_a07_finite_measurable_mark_atom_partition
-- name    : AvramDividend.Classical.avram_a07_finite_measurable_mark_atom_partition
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:38:56.89548+00:00
-- url     : https://prove2.me/theorems/a01e8db7-15d8-5696-b9d7-269c89ad7c19
-- title:
--   Finite disjoint measurable mark atom refinement
-- statement:
--   Finite disjoint measurable mark atom refinement. This is used to compare all finite-dimensional evaluations of the intrinsic jump measure with an independently constructed PRM using a common finite rectangle partition.
-- source:
--   Finite partition of time-mark rectangles for the same-space Lévy jump-measure law.

import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Fintype.EquivFin
open MeasureTheory Set

theorem AvramDividend.Classical.avram_a07_finite_measurable_mark_atom_partition
    {E : Type*} [MeasurableSpace E]
    (C : Set E) (hC : MeasurableSet C) (k : ℕ)
    (A : Fin k → Set E) (hA : ∀ i, MeasurableSet (A i)) :
    ∃ (m : ℕ) (B : Fin m → Set E) (J : Fin k → Finset (Fin m)),
      (∀ j, MeasurableSet (B j)) ∧ (∀ j, B j ⊆ C) ∧
      (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, A i ∩ C = ⋃ j ∈ J i, B j) := by sorry

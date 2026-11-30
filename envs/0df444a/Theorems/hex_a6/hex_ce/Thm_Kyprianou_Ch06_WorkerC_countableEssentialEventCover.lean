-- Prove2me | Theorems.hex_a6.hex_ce.Thm_Kyprianou_Ch06_WorkerC_countableEssentialEventCover
-- name    : Kyprianou.Ch06.WorkerC.countableEssentialEventCover
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:05:57.050229+00:00
-- url     : https://prove2.me/theorems/a6ce289a-f369-59f6-8baf-dd966f73a78c
-- title:
--   Countable essential subcover of measurable events in a probability space
-- statement:
--   Every family of measurable events indexed by a set admits a countable subset of those indices such that each event in the family is contained in the union of the selected events up to a null set.
-- source:
--   Finite-measure essential supremum lemma for local-time observation grids

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Set.Countable
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

/-- Any family of measurable events has a countable essential subcover
on a probability space, with indices restricted to the given set. -/

theorem Kyprianou.Ch06.WorkerC.countableEssentialEventCover {Omega I : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (A : I → Set Omega) (G : Set I) (hA : ∀ i ∈ G, MeasurableSet (A i)) :
    ∃ D : Set I, D.Countable ∧ D ⊆ G ∧
      ∀ i ∈ G, P (A i \ (⋃ j : D, A j.val)) = 0 := by
  sorry

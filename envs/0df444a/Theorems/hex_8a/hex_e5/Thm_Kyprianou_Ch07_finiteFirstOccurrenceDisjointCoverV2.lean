-- Prove2me | Theorems.hex_8a.hex_e5.Thm_Kyprianou_Ch07_finiteFirstOccurrenceDisjointCoverV2
-- name    : Kyprianou.Ch07.finiteFirstOccurrenceDisjointCoverV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:42:53.540037+00:00
-- url     : https://prove2.me/theorems/8ae59850-65ba-525c-9214-6ebf31caa9e6
-- title:
--   Finite first occurrences form a measurable partition
-- statement:
--   Given a finite sequence of measurable events ordered by index, record for each index the event that it is the first occurrence. These events are measurable, pairwise disjoint, and cover the union of all original events.
-- source:
--   Kyprianou (2006), Theorem 7.5, printed p. 184: supporting Lean lemma.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Nat.Find
open MeasureTheory Filter Set
set_option autoImplicit false

theorem Kyprianou.Ch07.finiteFirstOccurrenceDisjointCoverV2
    {Ω : Type} [MeasurableSpace Ω]
    (n : ℕ) (H : Fin n → Set Ω) (hH : ∀ i, MeasurableSet (H i)) :
    let A (i : Fin n) := {w | w ∈ H i ∧ ∀ j < i, w ∉ H j}
    (∀ i, MeasurableSet (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = ⋃ i, H i := by
  sorry

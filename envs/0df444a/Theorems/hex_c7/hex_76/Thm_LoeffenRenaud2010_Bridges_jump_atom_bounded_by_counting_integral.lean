-- Prove2me | Theorems.hex_c7.hex_76.Thm_LoeffenRenaud2010_Bridges_jump_atom_bounded_by_counting_integral
-- name    : LoeffenRenaud2010.Bridges.jump_atom_bounded_by_counting_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:53:42.56505+00:00
-- url     : https://prove2.me/theorems/c7762e63-5d40-5ebd-9750-1509aeda8322
-- title:
--   The reward of one marked atom is bounded by the counting integral
-- statement:
--   Restrict the source counting measure to the observed jump time, then map its Dirac mass to the observed mark.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.jump_atom_bounded_by_counting_integral {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (A : Set α) (hA : MeasurableSet A)
    (j : α → β) (hj : Measurable j) (g : β → ℝ≥0∞) (hg : Measurable g)
    (t : α) (ht : t ∈ A) :
    g (j t) ≤ ∫⁻ y, g y ∂((Measure.count.restrict A).map j) := by
  sorry

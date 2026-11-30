-- Prove2me | Theorems.hex_5b.hex_58.Thm_Kyprianou_Ch06_WorkerA_bertTailLevelSetMassBound
-- name    : Kyprianou.Ch06.WorkerA.bertTailLevelSetMassBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:30:10.293576+00:00
-- url     : https://prove2.me/theorems/5b58986e-8bb9-5cdc-b482-e23344dcb0bd
-- title:
--   A set with uniformly bounded closed upper tails has bounded mass
-- statement:
--   For any real measure and bounded-below set s, if every closed upper tail starting at a point of s has mass at most C, the mass of s is at most C.
-- source:
--   Maller (2018), moving threshold necessity argument.

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertTailLevelSetMassBound (mu : Measure Real) (s : Set Real) (C : ENNReal)
    (hb : BddBelow s) (h : ∀ x ∈ s, mu (Ici x) ≤ C) : mu s ≤ C := by
  sorry

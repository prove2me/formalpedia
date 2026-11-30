-- Prove2me | Theorems.hex_82.hex_da.Thm_Kyprianou_Ch04_finiteOrderedGridCoverV1
-- name    : Kyprianou.Ch04.finiteOrderedGridCoverV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:37:32.338164+00:00
-- url     : https://prove2.me/theorems/82dacba4-37bd-4b99-9c37-dee9f5596cf8
-- title:
--   finiteOrderedGridCoverV1
-- statement:
--   A finite nonempty linearly ordered set has a monotone natural-number enumeration clamped at its last element.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch04.finiteOrderedGridCoverV1 {α : Type} [LinearOrder α] (S : Finset α) (hS : S.Nonempty) :
    ∃ u : ℕ → α, Monotone u ∧ (∀ i, u i ∈ S) ∧
      ∀ x ∈ S, ∃ i ≤ S.card-1, u i = x := by
  sorry

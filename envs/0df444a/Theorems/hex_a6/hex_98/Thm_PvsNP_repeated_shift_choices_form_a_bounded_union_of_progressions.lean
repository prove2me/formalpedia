-- Prove2me | Theorems.hex_a6.hex_98.Thm_PvsNP_repeated_shift_choices_form_a_bounded_union_of_progressions
-- name    : PvsNP.repeated_shift_choices_form_a_bounded_union_of_progressions
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:19:00.753431+00:00
-- url     : https://prove2.me/theorems/a698455e-3dc2-53ec-9903-2cf349fb812f
-- title:
--   Repeated choices of bounded shifts reduce to common-stride progressions
-- statement:
--   Given shifts with positive group sizes, each full group contributes the same displacement. A target is reachable under a total choice budget exactly if it is a residue displacement plus a multiple of the common stride, where the residue uses fewer than one group at each shift and the remaining groups fit at the cheapest group size.
-- source:
--   Euclidean division of multiplicities for repeated disjunctive shift rules.

import Mathlib

open scoped BigOperators

theorem PvsNP.repeated_shift_choices_form_a_bounded_union_of_progressions {Shift : Type} [Fintype Shift]
    (delta cost : Shift → ℕ) (cheap : Shift)
    (positive : ∀ j, 0 < cost j) (minimal : ∀ j, cost cheap ≤ cost j)
    (stride budget displacement : ℕ) (equalValue : ∀ j, delta j * cost j = stride) :
    (∃ take : Shift → ℕ,
      (∑ j, take j) ≤ budget ∧ (∑ j, delta j * take j) = displacement) ↔
    ∃ residue : Shift → ℕ, (∀ j, residue j < cost j) ∧ ∃ groups : ℕ,
      (∑ j, residue j) + cost cheap * groups ≤ budget ∧
      displacement = (∑ j, delta j * residue j) + stride * groups := by sorry

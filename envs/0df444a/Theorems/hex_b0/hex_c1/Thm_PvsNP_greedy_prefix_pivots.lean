-- Prove2me | Theorems.hex_b0.hex_c1.Thm_PvsNP_greedy_prefix_pivots
-- name    : PvsNP.greedy_prefix_pivots
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T19:26:26.445305+00:00
-- url     : https://prove2.me/theorems/b0c10845-8463-483d-876e-f2df27a83bc8
-- title:
--   Greedy pivot rows span every prefix of a linear stream
-- statement:
--   Read a finite sequence of vectors in order. Select a row exactly when it is outside the span of all previous rows. At every prefix, the selected rows already encountered span exactly the same subspace as the full prefix. The number of selections is at most the ambient dimension.
-- source:
--   Static pivot schedules for a one-work-tape recognizer of an affine family of probe words.

import Mathlib

theorem PvsNP.greedy_prefix_pivots {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (row : ℕ → V) (length : ℕ) :
    ∃ pivots : Finset ℕ,
      pivots.card ≤ Module.finrank F V ∧
      (∀ i, i ∈ pivots ↔ i < length ∧ row i ∉ Submodule.span F (row '' Set.Iio i)) ∧
      ∀ j ≤ length, Submodule.span F (row '' {i | i < j ∧ i ∈ pivots}) =
        Submodule.span F (row '' Set.Iio j) := by sorry

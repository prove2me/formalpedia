-- Prove2me | Theorems.hex_9c.hex_f9.Thm_PvsNP_exists_hitting_tuple_of_miss_sum_lt
-- name    : PvsNP.exists_hitting_tuple_of_miss_sum_lt
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T20:37:07.200718+00:00
-- url     : https://prove2.me/theorems/9cf9857f-e7e9-5fda-aab1-45bd813fa789
-- title:
--   A fixed hitting tuple from a strict union bound
-- statement:
--   Each candidate excludes some test points. If the sum, over candidates, of the number of ordered length-k tuples consisting entirely of excluded points is strictly smaller than the number of all tuples, then one tuple contains a nonexcluded point for every candidate.
-- source:
--   Finite sampling step in the Reed–Muller low-weight mask construction.

import Mathlib

theorem PvsNP.exists_hitting_tuple_of_miss_sum_lt {Word Mask : Type*}
    [Fintype Word] [Fintype Mask] [DecidableEq Mask]
    (miss : Word → Finset Mask) (k : ℕ)
    (small : (∑ w : Word, (miss w).card ^ k) < Fintype.card Mask ^ k) :
    ∃ points : Fin k → Mask, ∀ w, ∃ i, points i ∉ miss w := by sorry

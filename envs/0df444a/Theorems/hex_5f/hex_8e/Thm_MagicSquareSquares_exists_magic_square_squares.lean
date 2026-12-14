-- Prove2me | Theorems.hex_5f.hex_8e.Thm_MagicSquareSquares_exists_magic_square_squares
-- name    : MagicSquareSquares.exists_magic_square_squares
-- status  : Open
-- author  : @LG
-- created : 2026-12-14T16:15:22.075027+00:00
-- url     : https://prove2.me/theorems/5f8ecd56-e64f-5bd6-bcf4-114509c231a7
-- title:
--   Goal — existence of a 3×3 magic square of distinct positive squares
-- statement:
--   The exact source target: there exists a 3×3 matrix of distinct positive perfect squares whose rows, columns, and both diagonals all sum to the same value t. The famous open magic-square-of-squares problem (0 excluded).
-- source:
--   https://lefttosolve.com/p/MagicSquares.exists_magic_square_squares ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/MagicSquares.lean

import Mathlib

namespace MagicSquareSquares
open BigOperators
theorem exists_magic_square_squares :
    ∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ,
       m.Injective2 ∧
       (∀ i j, 0 < (m i j) ∧ IsSquare (m i j)) ∧
       (∀ i, ∑ j, m i j = t) ∧
       (∀ j, ∑ i, m i j = t) ∧
       m 0 0 + m 1 1 + m 2 2 = t ∧
       m 0 2 + m 1 1 + m 2 0 = t := by sorry
end MagicSquareSquares

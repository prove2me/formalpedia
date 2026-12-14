-- Prove2me | Theorems.hex_bb.hex_06.Thm_MagicSquareSquares_magic_square_center
-- name    : MagicSquareSquares.magic_square_center
-- status  : Proved
-- author  : @LG
-- created : 2026-12-14T16:15:11.476391+00:00
-- url     : https://prove2.me/theorems/bb06d3cc-f37e-5d4a-8523-a792786932e9
-- title:
--   Structure — the centre is t/3
-- statement:
--   In any 3×3 magic square with common line sum t, the centre entry satisfies 3·m₁₁ = t (the four lines through the centre count it four times and every other cell once). A basic provable structural fact.
-- source:
--   https://lefttosolve.com/p/MagicSquares.exists_magic_square_squares ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/MagicSquares.lean

import Mathlib

namespace MagicSquareSquares
open BigOperators
theorem magic_square_center (m : Fin 3 → Fin 3 → ℕ) (t : ℕ)
    (hrows : ∀ i, ∑ j, m i j = t) (hcols : ∀ j, ∑ i, m i j = t)
    (hdiag1 : m 0 0 + m 1 1 + m 2 2 = t) (hdiag2 : m 0 2 + m 1 1 + m 2 0 = t) :
    3 * m 1 1 = t := by sorry
end MagicSquareSquares

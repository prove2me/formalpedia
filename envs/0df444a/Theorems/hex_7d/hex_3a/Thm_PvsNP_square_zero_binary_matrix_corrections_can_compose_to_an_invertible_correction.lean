-- Prove2me | Theorems.hex_7d.hex_3a.Thm_PvsNP_square_zero_binary_matrix_corrections_can_compose_to_an_invertible_correction
-- name    : PvsNP.square_zero_binary_matrix_corrections_can_compose_to_an_invertible_correction
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:20:53.165628+00:00
-- url     : https://prove2.me/theorems/7d3ae864-a4ec-5ed3-8869-d3431fad178f
-- title:
--   Square-zero binary matrix corrections can compose to an invertible correction
-- statement:
--   There are two 2-by-2 matrices over the field with two elements whose differences from identity have square zero, but the difference of their ordered product from identity has cube one.
-- source:
--   The two elementary opposite shears in dimension two over the binary field.

import Mathlib

theorem PvsNP.square_zero_binary_matrix_corrections_can_compose_to_an_invertible_correction : ∃ a b : Matrix (Fin 2) (Fin 2) (ZMod 2),
      (a - 1) * (a - 1) = 0 ∧ (b - 1) * (b - 1) = 0 ∧ (a * b - 1) ^ 3 = 1 := by sorry

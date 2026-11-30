-- Prove2me | Theorems.hex_a3.hex_22.Thm_Hadamard2396_exists_matrix
-- name    : Hadamard2396.exists_matrix
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T23:14:03.108568+00:00
-- url     : https://prove2.me/theorems/a322b709-e0af-518e-8fde-9a167ff74084
-- title:
--   Existence of a Hadamard Matrix of Order 2396
-- statement:
--   There exists a $2396\times2396$ integer matrix $H$ with $H_{ij}\in\{-1,1\}$ for every $i,j$ and $HH^{\mathsf T}=2396I_{2396}$.
-- source:
--   Egan, Kotsireas, London and Ó Catháin, Recent progress in the construction of Hadamard matrices (2026), Table 5, row 4p with p = 599. https://arxiv.org/abs/2610.27175

import Mathlib.Data.Matrix.Mul

namespace Hadamard2396

theorem exists_matrix :
    ∃ H : Matrix (Fin 2396) (Fin 2396) ℤ,
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      H * H.transpose = (2396 : ℤ) • (1 : Matrix (Fin 2396) (Fin 2396) ℤ) := by sorry

end Hadamard2396

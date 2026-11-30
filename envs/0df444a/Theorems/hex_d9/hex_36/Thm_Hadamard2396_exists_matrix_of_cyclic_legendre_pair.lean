-- Prove2me | Theorems.hex_d9.hex_36.Thm_Hadamard2396_exists_matrix_of_cyclic_legendre_pair
-- name    : Hadamard2396.exists_matrix_of_cyclic_legendre_pair
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T23:08:07.047953+00:00
-- url     : https://prove2.me/theorems/d9369f86-8fe9-5ec9-917e-c98b502bc988
-- title:
--   A cyclic Legendre pair of length 1197 yields a Hadamard matrix of order 2396
-- statement:
--   Let $a,b:\mathbb Z/1197\mathbb Z\to\{-1,1\}$. If $\sum_i(a_i a_{i+s}+b_i b_{i+s})=-2$ for every nonzero shift $s$, there exists a sign matrix $H$ of order $2396$ with $HH^{\mathsf T}=2396I_{2396}$. This is the known conditional construction specialized to length $1197$.
-- source:
--   Egan et al., Recent progress in the construction of Hadamard matrices (2026), §2.1, Theorem 4, equation (1) and its normalization discussion. https://arxiv.org/abs/2610.27175

import Mathlib.Data.Matrix.Mul

open scoped BigOperators

namespace Hadamard2396

theorem exists_matrix_of_cyclic_legendre_pair
    (a b : Fin 1197 → ℤ)
    (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hc : ∀ s : Fin 1197, s ≠ 0 →
      (∑ i : Fin 1197, (a i * a (i + s) + b i * b (i + s))) = -2) :
    ∃ H : Matrix (Fin 2396) (Fin 2396) ℤ,
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      H * H.transpose = (2396 : ℤ) • (1 : Matrix (Fin 2396) (Fin 2396) ℤ) := by sorry

end Hadamard2396

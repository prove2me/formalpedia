-- Prove2me | Theorems.hex_b3.hex_4d.Thm_PvsNP_upper_unitriangular_ordered_product_expansion_truncates
-- name    : PvsNP.upper_unitriangular_ordered_product_expansion_truncates
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:31:05.491307+00:00
-- url     : https://prove2.me/theorems/b34d8b6a-719e-58cf-abcb-0b1553a9371c
-- title:
--   Fixed-dimensional unitriangular products reduce to short ordered selections
-- statement:
--   Given a list of strictly upper triangular n by n matrices A over any semiring, multiply the corresponding matrices I+A in the original list order. The product equals the sum of products from all order-preserving selections of fewer than n original matrices. Equal matrices occurring at different positions are counted separately.
-- source:
--   Distributive expansion and additive index gaps in products of strictly upper triangular matrices.

import Mathlib

theorem PvsNP.upper_unitriangular_ordered_product_expansion_truncates {R : Type} [Semiring R] {n : ℕ}
    (values : List (Matrix (Fin n) (Fin n) R))
    (strict : ∀ A ∈ values, ∀ i j, j ≤ i → A i j = 0) :
    (values.map fun A => 1 + A).prod =
      ((values.sublists'.filter fun selection => decide (selection.length < n)).map
        List.prod).sum := by
  sorry

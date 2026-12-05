-- Prove2me | Theorems.hex_c4.hex_43.Thm_PvsNP_cauchy_factor_width
-- name    : PvsNP.cauchy_factor_width
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T02:10:07.571122+00:00
-- url     : https://prove2.me/theorems/c4438dcd-3081-593c-b620-1ad8c77fb2a5
-- title:
--   Intermediate width of a rectangular Cauchy matrix factorization
-- statement:
--   Let the row values and the column values be pairwise distinct within each list over a field, and assume every row value plus column value is nonzero. If there are at least as many rows as columns, every factorization of the reciprocal matrix through a third index set has intermediate width at least the number of columns.
-- source:
--   Classical Cauchy matrix rank, in the rectangular form used for ordered branching program width bounds.

import Mathlib

theorem PvsNP.cauchy_factor_width {F I J : Type} [Field F] [Fintype I] [Fintype J] {K : Type} [Fintype K]
    (a : I → F) (b : J → F)
    (rowDistinct : Function.Injective a) (colDistinct : Function.Injective b)
    (nonzero : ∀ i j, a i + b j ≠ 0) (enoughRows : Fintype.card J ≤ Fintype.card I)
    (left : Matrix I K F) (right : Matrix K J F)
    (factorization : left * right = Matrix.of (fun i j => (a i + b j)⁻¹)) :
    Fintype.card J ≤ Fintype.card K := by sorry

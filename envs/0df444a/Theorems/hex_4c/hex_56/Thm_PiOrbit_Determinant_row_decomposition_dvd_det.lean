-- Prove2me | Theorems.hex_4c.hex_56.Thm_PiOrbit_Determinant_row_decomposition_dvd_det
-- name    : PiOrbit.Determinant.row_decomposition_dvd_det
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-03T22:42:27.025494+00:00
-- url     : https://prove2.me/theorems/4c5620dc-f93c-5da0-9721-e01762400d3e
-- title:
--   A common power dividing a determinant from its row decomposition
-- statement:
--   Let the rows of a square matrix over a commutative ring be linear combinations of label vectors. The coefficient of label $j$ in row $i$ is $b^{e_{ij}}c_{ij}$. Whenever $c_{ij}$ is nonzero, $e_{ij}$ is the label cost minus the row offset, truncated at zero. Suppose that outside a set of $s$ labels every cost is at least $A$. If the matrix has $n$ rows with offsets $o_i$, its determinant is divisible by $b^{\max(0,(n-s)_+ A-\sum_i o_i)}$, where $(n-s)_+=\max(0,n-s)$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchDeterminant.lean#L67-L86

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open Finset Matrix

theorem PiOrbit.Determinant.row_decomposition_dvd_det {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (U : Matrix I I R) (b : R) (e : I → J → ℕ) (c : I → J → R) (v : J → I → R)
    (cost : J → ℕ) (offset : I → ℕ) (A : ℕ) (bad : Finset J)
    (hrow : ∀ i, U i = ∑ j, (b ^ e i j * c i j) • v j)
    (hexp : ∀ i j, c i j ≠ 0 → e i j = cost j - offset i)
    (hbad : ∀ j ∉ bad, A ≤ cost j) :
    b ^ ((Fintype.card I - bad.card) * A - ∑ i, offset i) ∣ U.det := by sorry

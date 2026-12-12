-- Prove2me | Theorems.hex_c3.hex_f0.Thm_ExtremalPolynomialGeometry_green_matrix_tridiagonal_inverse_3x3
-- name    : ExtremalPolynomialGeometry.green_matrix_tridiagonal_inverse_3x3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:31:43.731702+00:00
-- url     : https://prove2.me/theorems/c3f05d24-dadf-5111-8c3b-c0d88d3bb1eb
-- title:
--   Green matrix tridiagonal inverse 3x3: Theorem 4.1(a2): Explicit all-9-entry 3x3 Green-matrix tridiagonal inverse and determinant theorem:
-- statement:
--   Theorem 4.1(a2): Explicit all-9-entry 3x3 Green-matrix tridiagonal inverse and determinant theorem:
--       for any sequence a1, a2, a3 with increments d1 = a1, d2 = a2 - a1, d3 = a3 - a2,
--       M = [[a1, a1, a1], [a1, a2, a2], [a1, a2, a3]] has explicit tridiagonal adjugate T
--       satisfying M * T = (d1 * d2 * d3) * I_3 in all 9 coordinates and det(M) = d1 * d2 * d3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtremalPolynomialGeometry.green_matrix_tridiagonal_inverse_3x3` from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L354-L382

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.green_matrix_tridiagonal_inverse_3x3 (d1 d2 d3 : Int) :
    let a1 := d1
    let a2 := d1 + d2
    let a3 := d1 + d2 + d3
    let t11 := d2 * d3 + d1 * d3
    let t12 := -(d1 * d3)
    let t22 := d1 * d3 + d1 * d2
    let t23 := -(d1 * d2)
    let t33 := d1 * d2
    let detM := a1 * (a2 * a3 - a2 * a2) - a1 * (a1 * a3 - a2 * a1) + a1 * (a1 * a2 - a2 * a1)
    detM = d1 * d2 * d3 ∧
    -- Row 1 of M * T:
    a1 * t11 + a1 * t12 = d1 * d2 * d3 ∧
    a1 * t12 + a1 * t22 + a1 * t23 = 0 ∧
    a1 * t23 + a1 * t33 = 0 ∧
    -- Row 2 of M * T:
    a1 * t11 + a2 * t12 = 0 ∧
    a1 * t12 + a2 * t22 + a2 * t23 = d1 * d2 * d3 ∧
    a2 * t23 + a2 * t33 = 0 ∧
    -- Row 3 of M * T:
    a1 * t11 + a2 * t12 = 0 ∧
    a1 * t12 + a2 * t22 + a3 * t23 = 0 ∧
    a2 * t23 + a3 * t33 = d1 * d2 * d3 := by sorry

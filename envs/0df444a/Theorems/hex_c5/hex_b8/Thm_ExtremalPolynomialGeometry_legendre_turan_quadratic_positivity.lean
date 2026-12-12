-- Prove2me | Theorems.hex_c5.hex_b8.Thm_ExtremalPolynomialGeometry_legendre_turan_quadratic_positivity
-- name    : ExtremalPolynomialGeometry.legendre_turan_quadratic_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:33:39.753204+00:00
-- url     : https://prove2.me/theorems/c5b89457-d812-5fad-90f2-329fc547e4f5
-- title:
--   Legendre turan quadratic positivity: Theorem 6.1(a) remark: Exact quadratic-form completion certifying the Legendre Turan determinant
-- statement:
--   Theorem 6.1(a) remark: Exact quadratic-form completion certifying the Legendre Turan determinant
--       representation (n + 1) * (P_n^2 - P_{n-1}*P_{n+1}) = (n + 1)*P_n^2 - (2n + 1)*x*P_n*P_{n-1} + n*P_{n-1}^2
--       and unconditional positivity on every interior point satisfying (2n + 1)^2 * x^2 <= 4*n*(n + 1)
--       (cleared by denominator S > 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtremalPolynomialGeometry.legendre_turan_quadratic_positivity` from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L949-L978

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.legendre_turan_quadratic_positivity
    (n S x Pn Pnm : Int) (hn : 0 ≤ n) (hS : 0 < S)
    (hx : (2 * n + 1) ^ 2 * x ^ 2 ≤ 4 * n * (n + 1) * S ^ 2) :
    let quad := (n + 1) * S * Pn ^ 2 - (2 * n + 1) * x * Pn * Pnm + n * S * Pnm ^ 2
    4 * (n + 1) * S * quad
      = (2 * (n + 1) * S * Pn - (2 * n + 1) * x * Pnm) ^ 2
        + (4 * n * (n + 1) * S ^ 2 - (2 * n + 1) ^ 2 * x ^ 2) * Pnm ^ 2 ∧
    0 ≤ quad := by sorry

-- Prove2me | Theorems.hex_ae.hex_2a.Thm_ExtremalPolynomialGeometry_nikolskii_markov_telescoping_step
-- name    : ExtremalPolynomialGeometry.nikolskii_markov_telescoping_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:30:45.930385+00:00
-- url     : https://prove2.me/theorems/ae2a8c9f-175f-59d8-a2cb-c1e2923ad3f1
-- title:
--   Nikolskii markov telescoping step: Theorem 3.1(a1): Exact algebraic telescoping factorization driving the all-order L^2
-- statement:
--   Theorem 3.1(a1): Exact algebraic telescoping factorization driving the all-order L^2
--       Nikolskii-Markov closed form: (n + r + 1)^2 - (n - r)^2 = (2*r + 1) * (2*n + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtremalPolynomialGeometry.nikolskii_markov_telescoping_step` from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L249-L254

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.nikolskii_markov_telescoping_step (n r A : Int) :
    (n + r + 1) ^ 2 - (n - r) ^ 2 = (2 * r + 1) * (2 * n + 1) ∧
    ((n + r + 1) * A) ^ 2 - ((n - r) * A) ^ 2 = (2 * r + 1) * (2 * n + 1) * A ^ 2 := by sorry

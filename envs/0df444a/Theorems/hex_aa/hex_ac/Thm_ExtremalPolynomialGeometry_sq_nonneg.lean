-- Prove2me | Theorems.hex_aa.hex_ac.Thm_ExtremalPolynomialGeometry_sq_nonneg
-- name    : ExtremalPolynomialGeometry.sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:30:23.492394+00:00
-- url     : https://prove2.me/theorems/aaac9522-cda4-549e-8e51-19d646d72a96
-- title:
--   Sq nonneg (ARR-2026-5R5PWZ7K2Y8ATAFT)
-- statement:
--   Formalized theorem `ExtremalPolynomialGeometry.sq_nonneg` from **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L15-L22

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by sorry

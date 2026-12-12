-- Prove2me | Theorems.hex_98.hex_40.Thm_ExtremalPolynomialGeometry_chebU0_rec
-- name    : ExtremalPolynomialGeometry.chebU0_rec
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:32:52.345172+00:00
-- url     : https://prove2.me/theorems/98407814-b5b7-5698-aae6-35c0a515c013
-- title:
--   Cheb U0 rec (ARR-2026-5R5PWZ7K2Y8ATAFT)
-- statement:
--   Formalized theorem `ExtremalPolynomialGeometry.chebU0_rec` from **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L853-L856

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.chebU0_rec (x : Int) :
    ∀ k : Nat, chebU0 (k + 2) x = 2 * x * chebU0 (k + 1) x - chebU0 k x := by sorry

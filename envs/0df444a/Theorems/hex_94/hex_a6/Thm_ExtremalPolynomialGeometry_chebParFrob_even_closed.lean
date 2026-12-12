-- Prove2me | Theorems.hex_94.hex_a6.Thm_ExtremalPolynomialGeometry_chebParFrob_even_closed
-- name    : ExtremalPolynomialGeometry.chebParFrob_even_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:33:04.368992+00:00
-- url     : https://prove2.me/theorems/94a609ec-e23e-578d-8891-8f8f02081ae2
-- title:
--   Cheb Par Frob even closed (ARR-2026-5R5PWZ7K2Y8ATAFT)
-- statement:
--   Formalized theorem `ExtremalPolynomialGeometry.chebParFrob_even_closed` from **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L582-L593

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.chebParFrob_even_closed :
    ∀ m : Nat, 1 ≤ m →
      let n : Int := 2 * (m : Int)
      180 * (chebParFrob (2 * m) : Int)
        = n ^ 2 * (n + 2) ^ 2 * (9 * n ^ 4 + 36 * n ^ 3 + 68 * n ^ 2 + 64 * n - 112) := by sorry

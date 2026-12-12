-- Prove2me | Theorems.hex_95.hex_cf.Thm_ExtremalPolynomialGeometry_chebParW4_closed
-- name    : ExtremalPolynomialGeometry.chebParW4_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:32:14.397034+00:00
-- url     : https://prove2.me/theorems/95cfb253-fcdf-5ffa-bfb5-f8a4f5765ee5
-- title:
--   Cheb Par W4 closed (ARR-2026-5R5PWZ7K2Y8ATAFT)
-- statement:
--   Formalized theorem `ExtremalPolynomialGeometry.chebParW4_closed` from **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L557-L566

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.chebParW4_closed :
    ∀ n : Nat, 1 ≤ n →
      30 * (chebParW4 n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * (3 * (n : Int) ^ 2 + 6 * (n : Int) - 4) := by sorry

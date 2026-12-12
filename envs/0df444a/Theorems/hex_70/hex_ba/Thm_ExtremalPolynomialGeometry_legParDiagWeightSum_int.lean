-- Prove2me | Theorems.hex_70.hex_ba.Thm_ExtremalPolynomialGeometry_legParDiagWeightSum_int
-- name    : ExtremalPolynomialGeometry.legParDiagWeightSum_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:33:16.526317+00:00
-- url     : https://prove2.me/theorems/70bae851-5860-5aec-b9d4-552714f64226
-- title:
--   Leg Par Diag Weight Sum int (ARR-2026-5R5PWZ7K2Y8ATAFT)
-- statement:
--   Formalized theorem `ExtremalPolynomialGeometry.legParDiagWeightSum_int` from **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L652-L670

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.legParDiagWeightSum_int (n : Nat) :
    6 * (legParDiagWeightSum (n + 1) : Int)
      = ((n : Int) + 1) * ((n : Int) + 2) * ((n : Int) + 3) * ((n : Int) + 4)
        * (((n : Int) + 1) ^ 2 + 3 * ((n : Int) + 1) - 1) := by sorry

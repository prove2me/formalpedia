-- Prove2me | Theorems.hex_d1.hex_a2.Thm_ExtremalPolynomialGeometry_cheb_add
-- name    : ExtremalPolynomialGeometry.cheb_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:34:03.617476+00:00
-- url     : https://prove2.me/theorems/d1a2f35c-3ab1-5495-8178-bcf9fb782175
-- title:
--   Cheb add (ARR-2026-5R5PWZ7K2Y8ATAFT)
-- statement:
--   Formalized theorem `ExtremalPolynomialGeometry.cheb_add` from **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L884-L914

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.cheb_add (x : Int) (a : Nat) :
    ∀ k : Nat,
      chebT (a + k) x = chebT a x * chebT k x - (1 - x ^ 2) * chebU0 a x * chebU0 k x ∧
      chebU0 (a + k) x = chebT a x * chebU0 k x + chebU0 a x * chebT k x := by sorry

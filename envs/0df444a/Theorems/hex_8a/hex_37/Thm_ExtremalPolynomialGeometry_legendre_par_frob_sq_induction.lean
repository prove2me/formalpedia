-- Prove2me | Theorems.hex_8a.hex_37.Thm_ExtremalPolynomialGeometry_legendre_par_frob_sq_induction
-- name    : ExtremalPolynomialGeometry.legendre_par_frob_sq_induction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:33:52.079769+00:00
-- url     : https://prove2.me/theorems/8a370149-f9da-5eb7-b829-d4b712d8d0fd
-- title:
--   Legendre par frob sq induction: Theorem 5.1(a2): Genuine step-2 Nat inductions over BOTH parities proving BOTH the exact
-- statement:
--   Theorem 5.1(a2): Genuine step-2 Nat inductions over BOTH parities proving BOTH the exact
--       degree-8 Frobenius formula 96 * Tr((H_par^{(n)})^2) AND the exact degree-10 Legendre Rayleigh
--       numerator 120 * (v^T H_par^{(n)} v) for every n >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtremalPolynomialGeometry.legendre_par_frob_sq_induction` from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L672-L692

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.legendre_par_frob_sq_induction :
    ∀ n : Nat, 1 ≤ n →
      24 * (legParFrob4 n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * ((n : Int) + 3)
          * ((n : Int) ^ 4 + 6 * (n : Int) ^ 3 + 19 * (n : Int) ^ 2 + 30 * (n : Int) - 20) ∧
      60 * (legParRayleigh2 n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * ((n : Int) + 3)
          * (2 * (n : Int) ^ 6 + 18 * (n : Int) ^ 5 + 65 * (n : Int) ^ 4
             + 120 * (n : Int) ^ 3 + 53 * (n : Int) ^ 2 - 138 * (n : Int) + 60) := by sorry

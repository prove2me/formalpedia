-- Prove2me | Theorems.hex_8c.hex_31.Thm_ExtremalPolynomialGeometry_legendre_rayleigh_below_frob
-- name    : ExtremalPolynomialGeometry.legendre_rayleigh_below_frob
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:33:22.555352+00:00
-- url     : https://prove2.me/theorems/8c311d33-4edd-55fc-bd2c-931296430f1a
-- title:
--   Legendre rayleigh below frob: Theorem 5.1(a3): Exact non-asymptotic consistency of the Legendre-Schmidt spectral sandwich:
-- statement:
--   Theorem 5.1(a3): Exact non-asymptotic consistency of the Legendre-Schmidt spectral sandwich:
--       for every n >= 1, RQ_Leg(n)^2 <= Tr((H_par^{(n)})^2), with exact equality at n in {1, 2}
--       and strictly positive degree-10 polynomial margin in m = n - 3 for all n >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtremalPolynomialGeometry.legendre_rayleigh_below_frob` from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L694-L758

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.legendre_rayleigh_below_frob (n : Int) (hn : 1 ≤ n) :
    let lhs := 25 * n * (n + 1) * (n + 2) * (n + 3)
                 * (n ^ 4 + 6 * n ^ 3 + 19 * n ^ 2 + 30 * n - 20) * (n ^ 2 + 3 * n - 1) ^ 2
    let rhs := 6 * (2 * n ^ 6 + 18 * n ^ 5 + 65 * n ^ 4 + 120 * n ^ 3 + 53 * n ^ 2 - 138 * n + 60) ^ 2
    rhs ≤ lhs ∧ ((n = 1 ∨ n = 2) → rhs = lhs) := by sorry

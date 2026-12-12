-- Prove2me | Theorems.hex_75.hex_5c.Thm_ExtremalPolynomialGeometry_entrywise_monotone_rayleigh_list
-- name    : ExtremalPolynomialGeometry.entrywise_monotone_rayleigh_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:32:40.593747+00:00
-- url     : https://prove2.me/theorems/755cf477-1d23-5404-a9e7-90bebd977e87
-- title:
--   Entrywise monotone rayleigh list: Theorem 5.1(b2): Structural list induction proving entrywise strict quadratic-form dominance:
-- statement:
--   Theorem 5.1(b2): Structural list induction proving entrywise strict quadratic-form dominance:
--       if a nonempty list of positive weights w_k > 0 pairs entries a_k < b_k, then
--       sum(w_k * a_k) < sum(w_k * b_k), certifying strict parity-block dominance
--       lambda_max(H_par^{(n)}) > lambda_max(H_par^{(n-1)}) and lambda_max(G_par^{(n)}) > lambda_max(G_par^{(n-1)}).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtremalPolynomialGeometry.entrywise_monotone_rayleigh_list` from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L784-L806

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.entrywise_monotone_rayleigh_list
    (pairs : List (Int × Int × Int)) (hne : pairs ≠ [])
    (hpairs : ∀ t ∈ pairs, 0 < t.1 ∧ t.2.1 < t.2.2) :
    pairs.foldr (fun t acc => t.1 * t.2.1 + acc) 0
      < pairs.foldr (fun t acc => t.1 * t.2.2 + acc) 0 := by sorry

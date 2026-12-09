-- Prove2me | Theorems.hex_67.hex_e0.Thm_PolyReconfigCore_gram_sum_squares_zero_iff
-- name    : PolyReconfigCore.gram_sum_squares_zero_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:19:19.825114+00:00
-- url     : https://prove2.me/theorems/67e0a8ba-36bf-52c5-acd4-dd9faf4ef364
-- title:
--   Gram sum squares zero iff: Theorem 1 (Universal Section 1.3 Gram-Zero Uniqueness over Fin n):
-- statement:
--   Theorem 1 (Universal Section 1.3 Gram-Zero Uniqueness over Fin n):
--       For EVERY n : Nat and ANY vector p : Fin n -> Int:
--         sum_{i < n} p_i^2 = 0  <->  (forall i : Fin n, p_i = 0)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PolyReconfigCore.gram_sum_squares_zero_iff` from `lean/PolyReconfigCore.lean` (`ARR-2026-2FNF76TQBF8W0SRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Polynomial Decomposition, Discrete Tomography Switch, and Legendre Cross-Polytope Coupling Certificates", AIRR.SCIENCE record ARR-2026-2FNF76TQBF8W0SRK, https://airr.science/papers/ARR-2026-2FNF76TQBF8W0SRK/ (DOI: 10.5281/zenodo.24645616) â€” lean/PolyReconfigCore.lean#L36-L77

import Definitions.hex_cc.hex_32.Def_PolyReconfigCore_8W0SRK

open PolyReconfigCore

theorem PolyReconfigCore.gram_sum_squares_zero_iff {n : Nat} (p : Fin n → Int) :
    sumFin (fun i => p i * p i) = 0 ↔ ∀ i : Fin n, p i = 0 := by sorry

-- Prove2me | Theorems.hex_6a.hex_ac.Thm_PauliWeylQuantumRicci_k4_A1_factor
-- name    : PauliWeylQuantumRicci.k4_A1_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:35:03.184554+00:00
-- url     : https://prove2.me/theorems/6aacf18d-1f92-5f12-9639-93c34b668130
-- title:
--   K4 A1 factor: Theorem 23 (Exact Active-Region Factorization):
-- statement:
--   Theorem 23 (Exact Active-Region Factorization):
--       `q^2 + 14*p*q - 15*p^2 = (q - p)*(15*p + q)`, so for `p ≥ q ≥ 0` (`t = p/q ≥ 1`),
--       `4(x1^2 + S*x1) ≤ 15/2` immediately (Case 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PauliWeylQuantumRicci.k4_A1_factor` from `lean/PauliWeylQuantumRicci.lean` (`ARR-2026-6RQ26PJ1H997STG2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean#L422-L427

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem PauliWeylQuantumRicci.k4_A1_factor (p q : Int) :
    q * q + 14 * p * q - 15 * p * p = (q - p) * (15 * p + q) := by sorry

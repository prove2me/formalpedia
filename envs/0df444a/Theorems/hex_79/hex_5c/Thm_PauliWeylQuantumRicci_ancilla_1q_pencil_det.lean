-- Prove2me | Theorems.hex_79.hex_5c.Thm_PauliWeylQuantumRicci_ancilla_1q_pencil_det
-- name    : PauliWeylQuantumRicci.ancilla_1q_pencil_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:33:59.228703+00:00
-- url     : https://prove2.me/theorems/795c79b5-71df-5909-879a-67cd33114139
-- title:
--   Ancilla 1q pencil det: Theorem 11 (Universal Determinant Identity):
-- statement:
--   Theorem 11 (Universal Determinant Identity):
--       `det(M_B - λ1 M_A) = -16 * w2^2 * w3^2`, strictly negative whenever `w2, w3 > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PauliWeylQuantumRicci.ancilla_1q_pencil_det` from `lean/PauliWeylQuantumRicci.lean` (`ARR-2026-6RQ26PJ1H997STG2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean#L280-L286

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem PauliWeylQuantumRicci.ancilla_1q_pencil_det (w1 w2 w3 : Int) :
    ancillaD00 w1 w2 w3 * ancillaD11 w1 w2 w3 - ancillaD01 w1 w2 w3 * ancillaD01 w1 w2 w3 =
    -16 * (w2 * w2) * (w3 * w3) := by sorry

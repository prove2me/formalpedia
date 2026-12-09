-- Prove2me | Theorems.hex_9a.hex_96.Thm_PauliWeylQuantumRicci_depolarizing_d_exact_values
-- name    : PauliWeylQuantumRicci.depolarizing_d_exact_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:34:50.900067+00:00
-- url     : https://prove2.me/theorems/9a962a74-be4f-5875-b956-7bb4bbba0f0b
-- title:
--   Depolarizing d exact values: Theorem 20: Exact rational upper bounds `d^2 * (d + 3) / (2*(d + 1))` for `d = 2, 3, 4, 8`:
-- statement:
--   Theorem 20: Exact rational upper bounds `d^2 * (d + 3) / (2*(d + 1))` for `d = 2, 3, 4, 8`:
--       `10/3`, `27/4`, `56/5`, `352/9`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PauliWeylQuantumRicci.depolarizing_d_exact_values` from `lean/PauliWeylQuantumRicci.lean` (`ARR-2026-6RQ26PJ1H997STG2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean#L393-L400

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem PauliWeylQuantumRicci.depolarizing_d_exact_values :
    (2 * 2 * (2 + 3)) * 3 = 10 * (2 * (2 + 1)) ∧
    (3 * 3 * (3 + 3)) * 4 = 27 * (2 * (3 + 1)) ∧
    (4 * 4 * (4 + 3)) * 5 = 56 * (2 * (4 + 1)) ∧
    (8 * 8 * (8 + 3)) * 9 = 352 * (2 * (8 + 1)) := by sorry

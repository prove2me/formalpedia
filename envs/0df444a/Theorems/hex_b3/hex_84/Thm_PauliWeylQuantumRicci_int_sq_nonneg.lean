-- Prove2me | Theorems.hex_b3.hex_84.Thm_PauliWeylQuantumRicci_int_sq_nonneg
-- name    : PauliWeylQuantumRicci.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:33:34.181982+00:00
-- url     : https://prove2.me/theorems/b384c9a0-057a-58c9-942d-3d860076624f
-- title:
--   Int sq nonneg: Helper: every integer square is nonnegative
-- statement:
--   Helper: every integer square is nonnegative.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PauliWeylQuantumRicci.int_sq_nonneg` from `lean/PauliWeylQuantumRicci.lean` (`ARR-2026-6RQ26PJ1H997STG2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean#L74-L81

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem PauliWeylQuantumRicci.int_sq_nonneg (a : Int) : 0 ≤ a * a := by sorry

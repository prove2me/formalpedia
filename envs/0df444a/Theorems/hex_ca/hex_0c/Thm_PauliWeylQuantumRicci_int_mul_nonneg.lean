-- Prove2me | Theorems.hex_ca.hex_0c.Thm_PauliWeylQuantumRicci_int_mul_nonneg
-- name    : PauliWeylQuantumRicci.int_mul_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:33:26.022085+00:00
-- url     : https://prove2.me/theorems/ca0c1674-51d8-5706-a77c-de1dad1bcb0a
-- title:
--   Int mul nonneg: Helper: product of nonnegative integers is nonnegative
-- statement:
--   Helper: product of nonnegative integers is nonnegative.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PauliWeylQuantumRicci.int_mul_nonneg` from `lean/PauliWeylQuantumRicci.lean` (`ARR-2026-6RQ26PJ1H997STG2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean#L70-L72

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem PauliWeylQuantumRicci.int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by sorry

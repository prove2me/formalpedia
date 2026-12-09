-- Prove2me | Theorems.hex_4d.hex_31.Thm_PauliWeylQuantumRicci_ancilla_1q_B_minus_lam1_A_factor
-- name    : PauliWeylQuantumRicci.ancilla_1q_B_minus_lam1_A_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:33:50.908457+00:00
-- url     : https://prove2.me/theorems/4d31155c-3402-55cb-8467-7d075a946d52
-- title:
--   Ancilla 1q B minus lam1 A factor: Theorem 10 (Exact Factorization of `B1 - λ1 A1`):
-- statement:
--   Theorem 10 (Exact Factorization of `B1 - λ1 A1`):
--       `B1(b,c) - 2(w2 + w3) A1(b,c)` factors with an exact `(b - c)` factor.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PauliWeylQuantumRicci.ancilla_1q_B_minus_lam1_A_factor` from `lean/PauliWeylQuantumRicci.lean` (`ARR-2026-6RQ26PJ1H997STG2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean#L262-L268

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem PauliWeylQuantumRicci.ancilla_1q_B_minus_lam1_A_factor (w1 w2 w3 b c : Int) :
    ancillaB1 w1 w2 w3 b c - 2 * (w2 + w3) * ancillaA1 w1 w2 w3 b c =
    2 * w1 * (w1 - w2 + w3) * ((b - c) * (b - c)) - 2 * w2 * w3 * (3 * b + c) * (b - c) := by sorry

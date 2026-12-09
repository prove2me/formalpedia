-- Prove2me | Theorems.hex_49.hex_48.Thm_PauliWeylQuantumRicci_ancilla_1q_explicit_witness_identity
-- name    : PauliWeylQuantumRicci.ancilla_1q_explicit_witness_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:36:28.223168+00:00
-- url     : https://prove2.me/theorems/49486dfe-8dd9-52ad-a406-8b0d822c7042
-- title:
--   Ancilla 1q explicit witness identity: Theorem 13 (Denominator-Free Explicit Negative Witness Identity):
-- statement:
--   Theorem 13 (Denominator-Free Explicit Negative Witness Identity):
--       Setting `K = w1*(w1 - w2 + w3)`, `b = K + 2*w2*w3`, `c = K`,
--       we obtain `B1(b,c) - λ1 A1(b,c) = -8 * w2^2 * w3^2 * (K + 3*w2*w3)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PauliWeylQuantumRicci.ancilla_1q_explicit_witness_identity` from `lean/PauliWeylQuantumRicci.lean` (`ARR-2026-6RQ26PJ1H997STG2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean#L295-L306

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem PauliWeylQuantumRicci.ancilla_1q_explicit_witness_identity (w1 w2 w3 : Int) :
    let K := w1 * (w1 - w2 + w3)
    let b := K + 2 * w2 * w3
    let c := K
    ancillaB1 w1 w2 w3 b c - 2 * (w2 + w3) * ancillaA1 w1 w2 w3 b c =
    -8 * (w2 * w2) * (w3 * w3) * (K + 3 * w2 * w3) := by sorry

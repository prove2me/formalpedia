-- Prove2me | Theorems.hex_b7.hex_f1.Thm_QuantumEntanglementCatalysis_qutrit_qubit_sqrt_peak_8_over_7
-- name    : QuantumEntanglementCatalysis.qutrit_qubit_sqrt_peak_8_over_7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:27:59.070409+00:00
-- url     : https://prove2.me/theorems/b7f18952-5c9c-5b24-84de-8fc1153347ba
-- title:
--   Qutrit qubit sqrt peak 8 over 7: Theorem 8 (Thm 3.1a): Exact global square-root amplification peak
-- statement:
--   Theorem 8 (Thm 3.1a): Exact global square-root amplification peak
--       max_{P_0 in (0, 1]} P_c^*(P_0) / sqrt(P_0) = sqrt(8/7), attained uniquely at
--       P_0^* = 2/7 (P_c^*(2/7) = 4/7): proves the cleared-denominator polynomial
--       Cauchy-Schwarz identity (16*b + 42*a)^2 - 196*a*(16*b - 7*a) = 64*(7*a - 2*b)^2 >= 0,
--       whose vanishing uniquely forces 7*a = 2*b (P_0^* = 2/7).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.qutrit_qubit_sqrt_peak_8_over_7` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L241-L255

theorem QuantumEntanglementCatalysis.qutrit_qubit_sqrt_peak_8_over_7 (a b : Int) (ha : 0 < a) (hab : a ≤ b) :
    0 < 16 * b - 7 * a ∧
    (16 * b + 42 * a) * (16 * b + 42 * a) - 196 * a * (16 * b - 7 * a)
      = 64 * (7 * a - 2 * b) * (7 * a - 2 * b) ∧
    196 * a * (16 * b - 7 * a) ≤ (16 * b + 42 * a) * (16 * b + 42 * a) ∧
    16 * 2 * 7 - 7 * 2 * 2 = 14 * 14 := by sorry

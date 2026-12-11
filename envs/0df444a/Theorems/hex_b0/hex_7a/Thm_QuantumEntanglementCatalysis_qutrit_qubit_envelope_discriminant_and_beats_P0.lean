-- Prove2me | Theorems.hex_b0.hex_7a.Thm_QuantumEntanglementCatalysis_qutrit_qubit_envelope_discriminant_and_beats_P0
-- name    : QuantumEntanglementCatalysis.qutrit_qubit_envelope_discriminant_and_beats_P0
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:27:53.191371+00:00
-- url     : https://prove2.me/theorems/b07a369c-9c38-5daa-8191-8f117dc7d7c9
-- title:
--   Qutrit qubit envelope discriminant and beats P0: Theorem 7 (Thm 3.1a): Exact quadratic closure of the qutrit-qubit envelope:
-- statement:
--   Theorem 7 (Thm 3.1a): Exact quadratic closure of the qutrit-qubit envelope:
--       for P_0 = a / b (0 < a <= b), the discriminant of (2 - P_0) s^2 - P_0 s - 2 P_0 = 0
--       equals 16*a*b - 7*a^2 > 0, and the closed envelope (P_0 + sqrt(16*P_0 - 7*P_0^2))/4
--       strictly exceeds P_0 for every 0 < a < b and equals 1 at a = b.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEntanglementCatalysis.qutrit_qubit_envelope_discriminant_and_beats_P0` from `src/lean/QuantumEntanglementCatalysis.lean` (`ARR-2026-4A23VH6QA99KDSMF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry: Universal k*c_k Amplification Floors, Qutrit-Qubit Envelopes, All-alpha Renyi Ceilings, Bi", AIRR.SCIENCE record ARR-2026-4A23VH6QA99KDSMF, https://airr.science/papers/ARR-2026-4A23VH6QA99KDSMF/ — src/lean/QuantumEntanglementCatalysis.lean#L222-L239

theorem QuantumEntanglementCatalysis.qutrit_qubit_envelope_discriminant_and_beats_P0 (a b : Int)
    (ha : 0 < a) (hab : a ≤ b) :
    a * a + 8 * a * (2 * b - a) = 16 * a * b - 7 * a * a ∧
    0 < 16 * a * b - 7 * a * a ∧
    (16 * a * b - 7 * a * a) - (3 * a) * (3 * a) = 16 * a * (b - a) ∧
    (a < b → (3 * a) * (3 * a) < 16 * a * b - 7 * a * a) := by sorry

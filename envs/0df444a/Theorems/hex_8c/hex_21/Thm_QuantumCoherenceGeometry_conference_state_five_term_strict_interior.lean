-- Prove2me | Theorems.hex_8c.hex_21.Thm_QuantumCoherenceGeometry_conference_state_five_term_strict_interior
-- name    : QuantumCoherenceGeometry.conference_state_five_term_strict_interior
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:21:42.697638+00:00
-- url     : https://prove2.me/theorems/8c21a97c-f372-50da-af04-e450b4c4cc20
-- title:
--   Conference state five term strict interior: Theorem 11 (Thm 3.1b): Exact cleared-denominator strict interior placement
-- statement:
--   Theorem 11 (Thm 3.1b): Exact cleared-denominator strict interior placement
--       of even-d conference states rho_K in the coherence chain: with C_{l1}^2 = d - 1
--       and C_tr = 1/2, proves 1/(4*(d-1)^2) < (C_tr/C_{l1})^2 = 1/(4*(d-1)) < 1/4
--       for every d >= 3 via exact squared-denominator gaps.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.conference_state_five_term_strict_interior` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L229-L239

theorem QuantumCoherenceGeometry.conference_state_five_term_strict_interior (d : Int) (hd : 3 ≤ d) :
    4 * (d - 1) * (d - 1) - 4 * (d - 1) = 4 * ((d - 1) * (d - 2)) ∧
    4 * (d - 1) < 4 * (d - 1) * (d - 1) ∧
    4 < 4 * (d - 1) := by sorry

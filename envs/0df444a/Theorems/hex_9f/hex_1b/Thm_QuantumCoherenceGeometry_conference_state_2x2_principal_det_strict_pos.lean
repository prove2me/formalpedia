-- Prove2me | Theorems.hex_9f.hex_1b.Thm_QuantumCoherenceGeometry_conference_state_2x2_principal_det_strict_pos
-- name    : QuantumCoherenceGeometry.conference_state_2x2_principal_det_strict_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:22:00.078037+00:00
-- url     : https://prove2.me/theorems/9f1b08e6-fb0e-5d09-85f7-40dd5356e90a
-- title:
--   Conference state 2x2 principal det strict pos: Theorem 14 (Thm 4.1b & Thm 5.1b): Cleared-denominator 2x2 principal-minor
-- statement:
--   Theorem 14 (Thm 4.1b & Thm 5.1b): Cleared-denominator 2x2 principal-minor
--       determinant positivity det = diag^2 - off^2 > 0 for all d >= 3 across all
--       three families:
--       (i) even conference state rho_K: cleared det (d-1)*1^2 - 1 = d - 2 > 0;
--       (ii) odd Paley state rho_{K_q}: cleared det d*1^2 - 1 = d - 1 > 0;
--       (iii) anti-coherent state rho_perp: cleared det (d-1)^2 - 1 = d*(d - 2) > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.conference_state_2x2_principal_det_strict_pos` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L270-L284

theorem QuantumCoherenceGeometry.conference_state_2x2_principal_det_strict_pos (d : Int) (hd : 3 ≤ d) :
    (d - 1) * (1 * 1) - 1 = d - 2 ∧
    0 < (d - 1) * (1 * 1) - 1 ∧
    0 < d * (1 * 1) - 1 ∧
    (d - 1) * (d - 1) - 1 = d * (d - 2) ∧
    0 < (d - 1) * (d - 1) - 1 := by sorry

-- Prove2me | Theorems.hex_b1.hex_2d.Thm_QuantumCoherenceGeometry_dio_vs_sio_distillation_gap_monotone_ascent
-- name    : QuantumCoherenceGeometry.dio_vs_sio_distillation_gap_monotone_ascent
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:22:06.227615+00:00
-- url     : https://prove2.me/theorems/b12df875-3c18-5eed-9a98-92798722fd3e
-- title:
--   Dio vs sio distillation gap monotone ascent: Theorem 15 (Thm 4.1b): Quantified nonlinear strict monotonicity of the
-- statement:
--   Theorem 15 (Thm 4.1b): Quantified nonlinear strict monotonicity of the
--       even-d conference-state DIO-vs.-SIO fidelity gap g(d) = 1/2 - 1/(2*sqrt(d-1)):
--       for any 4 <= d1 < d2 and scaled gaps g1, g2 with 0 < Z - 2*g_i satisfying
--       (Z - 2*g1)^2 * (d1 - 1) = Z^2 = (Z - 2*g2)^2 * (d2 - 1), proves strictly
--       g1 < g2 (monotone ascent toward the maximal gap 1/2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.dio_vs_sio_distillation_gap_monotone_ascent` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L286-L317

theorem QuantumCoherenceGeometry.dio_vs_sio_distillation_gap_monotone_ascent (d1 d2 Z g1 g2 : Int)
    (hd1 : 4 ≤ d1) (hlt : d1 < d2)
    (hp1 : 0 < Z - 2 * g1) (hp2 : 0 < Z - 2 * g2)
    (heq1 : (Z - 2 * g1) * (Z - 2 * g1) * (d1 - 1) = Z * Z)
    (heq2 : (Z - 2 * g2) * (Z - 2 * g2) * (d2 - 1) = Z * Z) :
    g1 < g2 := by sorry

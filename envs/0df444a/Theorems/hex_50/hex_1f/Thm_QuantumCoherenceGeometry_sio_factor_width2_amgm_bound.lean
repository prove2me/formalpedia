-- Prove2me | Theorems.hex_50.hex_1f.Thm_QuantumCoherenceGeometry_sio_factor_width2_amgm_bound
-- name    : QuantumCoherenceGeometry.sio_factor_width2_amgm_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:21:54.349918+00:00
-- url     : https://prove2.me/theorems/501f0205-6320-5305-a8e6-4e7d48dbd01c
-- title:
--   Sio factor width2 amgm bound: Theorem 13 (Thm 4.1a): Exact AM-GM defect behind the factor-width-2 SIO
-- statement:
--   Theorem 13 (Thm 4.1a): Exact AM-GM defect behind the factor-width-2 SIO
--       distillation characterization F_SIO(rho, 2) = 1/2 + max sum |rho_{ab}|*sqrt(w_ab*w_ba):
--       4*w_ab*w_ba <= (w_ab + w_ba)^2 with exact SOS defect (w_ab - w_ba)^2 >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.sio_factor_width2_amgm_bound` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L260-L268

theorem QuantumCoherenceGeometry.sio_factor_width2_amgm_bound (wab wba : Int) :
    (wab + wba) * (wab + wba) - 4 * wab * wba = (wab - wba) * (wab - wba) ∧
    4 * wab * wba ≤ (wab + wba) * (wab + wba) := by sorry

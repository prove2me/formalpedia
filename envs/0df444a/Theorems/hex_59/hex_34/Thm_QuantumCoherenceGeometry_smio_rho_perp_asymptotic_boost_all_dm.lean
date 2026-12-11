-- Prove2me | Theorems.hex_59.hex_34.Thm_QuantumCoherenceGeometry_smio_rho_perp_asymptotic_boost_all_dm
-- name    : QuantumCoherenceGeometry.smio_rho_perp_asymptotic_boost_all_dm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:22:42.14003+00:00
-- url     : https://prove2.me/theorems/5934c4eb-b425-5deb-8d90-9cd1f97cb1d9
-- title:
--   Smio rho perp asymptotic boost all dm: Theorem 21 (Thm 5.1b): Universal all-(d, m) asymptotic catalytic boost factor
-- statement:
--   Theorem 21 (Thm 5.1b): Universal all-(d, m) asymptotic catalytic boost factor
--       P_inf / P_0 = d*(m - 1)/m > 1 for every d >= 3, m >= 2 (yielding unbounded
--       d/2-fold amplification at m = 2, and exact 3/2x at d = 3, m = 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.smio_rho_perp_asymptotic_boost_all_dm` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L437-L446

theorem QuantumCoherenceGeometry.smio_rho_perp_asymptotic_boost_all_dm (d m : Int)
    (hd : 3 ≤ d) (hm : 2 ≤ m) :
    m < d * (m - 1) ∧
    d * (m - 1) - m = (d - 2) * (m - 1) + (m - 2) := by sorry

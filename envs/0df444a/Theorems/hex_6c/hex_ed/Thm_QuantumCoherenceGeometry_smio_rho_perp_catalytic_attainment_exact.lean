-- Prove2me | Theorems.hex_6c.hex_ed.Thm_QuantumCoherenceGeometry_smio_rho_perp_catalytic_attainment_exact
-- name    : QuantumCoherenceGeometry.smio_rho_perp_catalytic_attainment_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:22:35.964342+00:00
-- url     : https://prove2.me/theorems/6ced2246-8bf0-54f1-ab7c-641e8611fd89
-- title:
--   Smio rho perp catalytic attainment exact: Theorem 20 (Thm 5.1b): Exact all-(d, m, k) catalytic attainment certificate
-- statement:
--   Theorem 20 (Thm 5.1b): Exact all-(d, m, k) catalytic attainment certificate
--       for rho_perp x |Phi_k> -> |Phi_m> x |Phi_k> under sMIO:
--       proves alpha*(d, m, k) = (d*k - d + 1)/((d - 1)*(m*k - 1)) obeys
--       0 < alpha* <= 1 for EVERY d >= 2, m >= 2, k >= 1, and achieves exact
--       strict catalytic boost alpha*(k) > alpha*(1) = 1/((d - 1)*(m - 1))
--       whenever d >= 3 and k >= 2 (with exact excess (k-1)*((d-1)*(m-1)-1) > 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.smio_rho_perp_catalytic_attainment_exact` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L402-L435

theorem QuantumCoherenceGeometry.smio_rho_perp_catalytic_attainment_exact (d m k : Int)
    (hd : 2 ≤ d) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    let num := d * k - d + 1
    let den := (d - 1) * (m * k - 1)
    0 < num ∧
    num ≤ den ∧
    (m - 1) * num - (m * k - 1) = (k - 1) * ((d - 1) * (m - 1) - 1) ∧
    (3 ≤ d → 2 ≤ k → m * k - 1 < (m - 1) * num) := by sorry

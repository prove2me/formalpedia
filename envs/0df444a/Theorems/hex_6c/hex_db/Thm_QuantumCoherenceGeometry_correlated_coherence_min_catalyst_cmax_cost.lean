-- Prove2me | Theorems.hex_6c.hex_db.Thm_QuantumCoherenceGeometry_correlated_coherence_min_catalyst_cmax_cost
-- name    : QuantumCoherenceGeometry.correlated_coherence_min_catalyst_cmax_cost
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:22:47.554438+00:00
-- url     : https://prove2.me/theorems/6cdbee80-615a-5e24-9f99-fe8ccf96cff2
-- title:
--   Correlated coherence min catalyst cmax cost: Theorem 22 (Thm 6.1a): Mandatory minimum coherence cost C_max(sigma_C) >=
-- statement:
--   Theorem 22 (Thm 6.1a): Mandatory minimum coherence cost C_max(sigma_C) >=
--       C_max(tau) - C_max(rho) > 0 for correlated coherence catalysis under MIO
--       when C_R(rho) < C_R(tau): from (1 + r_t) <= (1 + r_p)*(1 + r_c) (cleared
--       by Z > 0), forces strictly positive r_c > 0 (forbidding incoherent catalysts).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.correlated_coherence_min_catalyst_cmax_cost` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L452-L470

theorem QuantumCoherenceGeometry.correlated_coherence_min_catalyst_cmax_cost (rp rt rc Z : Int)
    (hZ : 0 < Z) (hrp : 0 ≤ rp) (hlt : rp < rt)
    (hcap : Z * (Z + rt) ≤ (Z + rp) * (Z + rc)) :
    0 < rc := by sorry

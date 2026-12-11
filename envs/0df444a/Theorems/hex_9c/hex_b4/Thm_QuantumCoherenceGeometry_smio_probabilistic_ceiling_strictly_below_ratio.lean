-- Prove2me | Theorems.hex_9c.hex_b4.Thm_QuantumCoherenceGeometry_smio_probabilistic_ceiling_strictly_below_ratio
-- name    : QuantumCoherenceGeometry.smio_probabilistic_ceiling_strictly_below_ratio
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:22:24.00589+00:00
-- url     : https://prove2.me/theorems/9cb4cddc-3b07-5c3b-bcad-0793988aaf7d
-- title:
--   Smio probabilistic ceiling strictly below ratio: Theorem 18 (Thm 5.1a): Strict tightening of the single-copy selective-MIO
-- statement:
--   Theorem 18 (Thm 5.1a): Strict tightening of the single-copy selective-MIO
--       ceiling C_R(rho)/C_R(tau) strictly below the asymptotic/catalytic ceiling
--       (1 + C_R(rho))/(1 + C_R(tau)) whenever 0 < C_R(rho) < C_R(tau).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.smio_probabilistic_ceiling_strictly_below_ratio` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L359-L370

theorem QuantumCoherenceGeometry.smio_probabilistic_ceiling_strictly_below_ratio (rp rt Z : Int)
    (hZ : 0 < Z) (hrp : 0 < rp) (hlt : rp < rt) :
    (Z + rp) * rt - rp * (Z + rt) = Z * (rt - rp) ∧
    rp * (Z + rt) < (Z + rp) * rt ∧
    0 < rp * (Z + rt) := by sorry

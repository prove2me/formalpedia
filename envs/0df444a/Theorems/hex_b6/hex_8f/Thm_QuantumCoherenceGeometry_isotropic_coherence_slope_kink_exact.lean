-- Prove2me | Theorems.hex_b6.hex_8f.Thm_QuantumCoherenceGeometry_isotropic_coherence_slope_kink_exact
-- name    : QuantumCoherenceGeometry.isotropic_coherence_slope_kink_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:21:36.359745+00:00
-- url     : https://prove2.me/theorems/b68f9481-e26b-599a-a0f1-3dc2cb97b6e2
-- title:
--   Isotropic coherence slope kink exact: Theorem 10 (Thm 3.1b): Exact eigenvalue-trace conservation and (d - 1)-fold
-- statement:
--   Theorem 10 (Thm 3.1b): Exact eigenvalue-trace conservation and (d - 1)-fold
--       robustness slope kink on the isotropic family rho_p = p*|+_d><+_d| + (1-p)*I_d/d:
--       (i) for any d >= 2, Z > 0, p, the eigenvalues lam_+ = (Z + (d-1)*p)/d (mult 1)
--           and lam_- = (Z - p)/d (mult d - 1) sum identically to d*Z (exact trace 1);
--       (ii) for every symmetric displacement q > 0 and d >= 3, the positive-branch
--            robustness slope (d - 1)*q strictly exceeds the negative-branch slope q
--            by exact factor d - 1 (difference (d - 2)*q > 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.isotropic_coherence_slope_kink_exact` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L211-L227

theorem QuantumCoherenceGeometry.isotropic_coherence_slope_kink_exact (d p q Z : Int)
    (hd : 3 ≤ d) (hq : 0 < q) (hZ : 0 < Z) :
    (Z + (d - 1) * p) + (d - 1) * (Z - p) = d * Z ∧
    0 < d * Z ∧
    (d - 1) * q - q = (d - 2) * q ∧
    q < (d - 1) * q := by sorry

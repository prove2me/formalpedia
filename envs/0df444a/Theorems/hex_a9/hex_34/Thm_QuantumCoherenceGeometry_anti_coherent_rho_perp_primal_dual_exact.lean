-- Prove2me | Theorems.hex_a9.hex_34.Thm_QuantumCoherenceGeometry_anti_coherent_rho_perp_primal_dual_exact
-- name    : QuantumCoherenceGeometry.anti_coherent_rho_perp_primal_dual_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:21:24.691843+00:00
-- url     : https://prove2.me/theorems/a93450dd-2067-506b-b42f-8c48f816cb74
-- title:
--   Anti coherent rho perp primal dual exact: Theorem 8 (Thm 3.1b): Cleared-denominator primal-dual certificate on the
-- statement:
--   Theorem 8 (Thm 3.1b): Cleared-denominator primal-dual certificate on the
--       anti-coherent projector rho_perp = (I_d - |+_d><+_d|)/(d - 1) for all d >= 2.
--       Scaling by D = d*(d - 1), diag entry is a = d - 1 and off-diag is b = -1:
--       certifies (i) exact trace d*a = D and exact l1-norm d*(d-1)*|b| = D (C_{l1} = 1);
--       (ii) exact primal mixture (d - 1)*rho_perp + |+_d><+_d| = I_d on both diagonal
--            and off-diagonal entries, certifying C_R(rho_perp) <= 1/(d - 1);
--       (iii) exact dual witness inner product (d - 1)*Tr(W_- rho_perp) = d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.anti_coherent_rho_perp_primal_dual_exact` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L166-L189

theorem QuantumCoherenceGeometry.anti_coherent_rho_perp_primal_dual_exact (d : Int) (hd : 2 ≤ d) :
    let D := d * (d - 1)
    let a := d - 1
    let b := (-1 : Int)
    0 < D ∧
    d * a = D ∧
    d * (d - 1) * (Int.natAbs b : Int) = D ∧
    -- Primal mixture (d - 1)*rho_perp + |+_d><+_d| = I_d (scaled by D):
    -- diagonal entry: (d - 1)*a + (d - 1) = d*(d - 1) = D;
    -- off-diagonal entry: (d - 1)*b + (d - 1) = 0:
    (d - 1) * a + (d - 1) = D ∧
    (d - 1) * b + (d - 1) = 0 ∧
    -- Dual witness W_- = d/(d-1)*(I_d - |+><+|) inner product:
    -- d*a*a + d*(d-1)*b*b = d*(d-1)*(d-1 + 1) = d*D (giving Tr(W_- rho_perp) = d/(d-1)):
    d * (a * a) + d * (d - 1) * (b * b) = d * D := by sorry

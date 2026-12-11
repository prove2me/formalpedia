-- Prove2me | Theorems.hex_b9.hex_3f.Thm_QuantumThermomajorization_qubit_d2_thermomajorization_dminf_equiv
-- name    : QuantumThermomajorization.qubit_d2_thermomajorization_dminf_equiv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:24:53.189664+00:00
-- url     : https://prove2.me/theorems/b93f52b2-992c-5095-8fc7-b911bf8b63bb
-- title:
--   Qubit d2 thermomajorization dminf equiv: Theorem 15 (Thm 5.1a): Exact single-qubit (d = 2) thermomajorization equivalence
-- statement:
--   Theorem 15 (Thm 5.1a): Exact single-qubit (d = 2) thermomajorization equivalence
--       for opposite-side states p_1 < g_1 < q_1 (g_1 >= g_2 > 0, g_1 + g_2 = Z):
--       (i) L_g(p)(g_1) >= q_1 iff g_2*p_1 <= g_1*(Z - q_1) (D_{-inf}(p||g) >= D_{-inf}(q||g));
--       (ii) whenever this holds, D_inf(p||g) >= D_inf(q||g) ((Z - p_1)*g_1 >= q_1*g_2)
--            follows automatically via g_2*((Z - p_1)*g_1 - q_1*g_2)
--            = g_1*(g_1*(Z - q_1) - g_2*p_1) + Z*(g_1 - g_2)*(q_1 - g_1) >= 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.qubit_d2_thermomajorization_dminf_equiv` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L326-L352

theorem QuantumThermomajorization.qubit_d2_thermomajorization_dminf_equiv (g1 g2 Z p1 q1 : Int)
    (hg2 : 0 < g2) (h12 : g2 ≤ g1) (hsum : g1 + g2 = Z) (hq1 : g1 < q1) :
    (g1 * (Z - p1) + (g1 - g2) * p1) - q1 * g1 = g1 * (Z - q1) - g2 * p1 ∧
    (q1 * g1 ≤ g1 * (Z - p1) + (g1 - g2) * p1 ↔ g2 * p1 ≤ g1 * (Z - q1)) ∧
    g2 * ((Z - p1) * g1 - q1 * g2)
      = g1 * (g1 * (Z - q1) - g2 * p1) + Z * (g1 - g2) * (q1 - g1) ∧
    (g2 * p1 ≤ g1 * (Z - q1) → q1 * g2 ≤ (Z - p1) * g1) := by sorry

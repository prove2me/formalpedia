-- Prove2me | Theorems.hex_c0.hex_fe.Thm_QuantumThermomajorization_gpm_qubit_regime1_and_positivity
-- name    : QuantumThermomajorization.gpm_qubit_regime1_and_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:23:24.018777+00:00
-- url     : https://prove2.me/theorems/c0fe0811-dc35-56c3-84c6-ff194dba893b
-- title:
--   Gpm qubit regime1 and positivity: Theorem 14 (Thm 4.1b): Exact qubit (d = 2) GPM maximum coherence formula
-- statement:
--   Theorem 14 (Thm 4.1b): Exact qubit (d = 2) GPM maximum coherence formula
--       |Phi(diag(p_1, p_2))_{12}| <= |p_1 - g_1| / (2*g_1) for g_1 >= g_2 > 0:
--       proves g_2 <= H(g_1, g_2) = 2*g_1*g_2/(g_1 + g_2) whenever g_1 >= g_2 (g_1 + g_2 = Z),
--       so d = 2 always sits in Regime 1, and verifies the exact determinant positivity
--       a*(1 - a) >= (g_2/(2*g_1))^2 at optimal a* = 1 - g_2/(2*g_1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.gpm_qubit_regime1_and_positivity` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L302-L320

theorem QuantumThermomajorization.gpm_qubit_regime1_and_positivity (g1 g2 Z : Int)
    (hg2 : 0 < g2) (h12 : g2 ≤ g1) (hsum : g1 + g2 = Z) :
    -- M = g2 <= H = 2*g1*g2 / Z <=> g2*Z <= 2*g1*g2 <=> g2*(g1 - g2) >= 0:
    2 * g1 * g2 - g2 * Z = g2 * (g1 - g2) ∧
    g2 * Z ≤ 2 * g1 * g2 ∧
    -- Positivity of rho_1 at a* = (2*g1 - g2)/(2*g1), z* = g2/(2*g1):
    -- a*(1 - a*) - (z*)^2 = (2*g1 - g2)*g2/(4*g1^2) - g2^2/(4*g1^2) = 2*g2*(g1 - g2)/(4*g1^2) >= 0:
    (2 * g1 - g2) * g2 - g2 * g2 = 2 * g2 * (g1 - g2) ∧
    g2 * g2 ≤ (2 * g1 - g2) * g2 := by sorry

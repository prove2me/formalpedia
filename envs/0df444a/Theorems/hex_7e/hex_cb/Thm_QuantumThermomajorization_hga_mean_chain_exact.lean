-- Prove2me | Theorems.hex_7e.hex_cb.Thm_QuantumThermomajorization_hga_mean_chain_exact
-- name    : QuantumThermomajorization.hga_mean_chain_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:24:40.844644+00:00
-- url     : https://prove2.me/theorems/7ecbf3ab-e181-5913-bce7-70b1cf36cbd5
-- title:
--   Hga mean chain exact: Theorem 11 (Thm 4.1a): Exact H(g_a, g_b) <= G(g_a, g_b) <= A(g_a, g_b) ordering
-- statement:
--   Theorem 11 (Thm 4.1a): Exact H(g_a, g_b) <= G(g_a, g_b) <= A(g_a, g_b) ordering
--       for all g_a >= g_b > 0: proves cleared-denominator H <= G <= A with exact
--       defects (g_a - g_b)^2 >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.hga_mean_chain_exact` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L232-L249

theorem QuantumThermomajorization.hga_mean_chain_exact (ga gb : Int) (hgb : 0 < gb) (hab : gb ≤ ga) :
    -- A^2 - G^2 = ((ga - gb)/2)^2:
    (ga + gb) * (ga + gb) - 4 * ga * gb = (ga - gb) * (ga - gb) ∧
    4 * ga * gb ≤ (ga + gb) * (ga + gb) ∧
    -- G^2 - H^2 = ga*gb*(ga - gb)^2 / (ga + gb)^2:
    ga * gb * ((ga + gb) * (ga + gb)) - (2 * ga * gb) * (2 * ga * gb)
      = ga * gb * ((ga - gb) * (ga - gb)) ∧
    (2 * ga * gb) * (2 * ga * gb) ≤ ga * gb * ((ga + gb) * (ga + gb)) := by sorry

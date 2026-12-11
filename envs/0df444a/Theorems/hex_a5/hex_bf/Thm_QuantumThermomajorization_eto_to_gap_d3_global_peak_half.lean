-- Prove2me | Theorems.hex_a5.hex_bf.Thm_QuantumThermomajorization_eto_to_gap_d3_global_peak_half
-- name    : QuantumThermomajorization.eto_to_gap_d3_global_peak_half
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:24:35.458736+00:00
-- url     : https://prove2.me/theorems/a5bf5f0d-33c6-55e8-b549-0edfe316a72c
-- title:
--   Eto to gap d3 global peak half: Theorem 9 (Thm 3.1c): Exact global peak 1/2 of the d = 3 TO-vs-ETO L^1 gap
-- statement:
--   Theorem 9 (Thm 3.1c): Exact global peak 1/2 of the d = 3 TO-vs-ETO L^1 gap
--       at g = (1/2, 1/4, 1/4):
--       (i) for g_1 >= 1/2 (2*g_1 >= Z), 4*g_2*g_3 <= g_1^2 via
--           g_1^2 - 4*g_2*g_3 = (g_2 - g_3)^2 + Z*(2*g_1 - Z) >= 0;
--       (ii) for g_1 <= 1/2 (2*g_1 <= Z), 4*(g_1 - g_2)*(g_1 - g_3) <= g_1^2 via
--           g_1^2 - 4*(g_1 - g_2)*(g_1 - g_3) = (g_2 - g_3)^2 + (Z - 2*g_1)*(4*g_1 - Z) >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.eto_to_gap_d3_global_peak_half` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L183-L212

theorem QuantumThermomajorization.eto_to_gap_d3_global_peak_half (g1 g2 g3 Z : Int)
    (hsum : g1 + g2 + g3 = Z) (hg3 : 0 < g3) (h32 : g3 ≤ g2) (h21 : g2 ≤ g1) :
    -- Regime 1 (2*g1 >= Z): g2 + g3 = Z - g1, so 4*g2*g3 = (Z - g1)^2 - (g2 - g3)^2, hence
    -- g1^2 - 4*g2*g3 = (g2 - g3)^2 + g1^2 - (Z - g1)^2 = (g2 - g3)^2 + Z*(2*g1 - Z)!
    (2 * g1 ≥ Z → 4 * g2 * g3 ≤ g1 * g1) ∧
    (g1 * g1 - 4 * g2 * g3 = (g2 - g3) * (g2 - g3) + Z * (2 * g1 - Z)) ∧
    -- Regime 2 (2*g1 <= Z): (g1 - g2) + (g1 - g3) = 3*g1 - Z <= g1, so
    -- g1^2 - 4*(g1 - g2)*(g1 - g3) = (g2 - g3)^2 + (Z - 2*g1)*(4*g1 - Z) >= 0!
    -- (Note 3*g1 >= g1 + g2 + g3 = Z => 4*g1 - Z >= g1 > 0!)
    (2 * g1 ≤ Z → 4 * (g1 - g2) * (g1 - g3) ≤ g1 * g1) ∧
    (g1 * g1 - 4 * (g1 - g2) * (g1 - g3) = (g2 - g3) * (g2 - g3) + (Z - 2 * g1) * (4 * g1 - Z)) := by sorry

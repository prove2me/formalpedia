-- Prove2me | Theorems.hex_6e.hex_77.Thm_QuantumThermomajorization_eto_to_gap_d3_identity_and_continuity
-- name    : QuantumThermomajorization.eto_to_gap_d3_identity_and_continuity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:23:06.787254+00:00
-- url     : https://prove2.me/theorems/6e774664-b556-5de0-a23a-7b10d1868d9d
-- title:
--   Eto to gap d3 identity and continuity: Theorem 8 (Thm 3.1b): Exact d = 3 TO-vs-ETO L^1 gap identity and continuity
-- statement:
--   Theorem 8 (Thm 3.1b): Exact d = 3 TO-vs-ETO L^1 gap identity and continuity
--       across g_1 = 1/2: for g_1 + g_2 + g_3 = Z with g_1 >= g_2 >= g_3 > 0,
--       when 2*g_1 >= Z (i.e. g_1 >= 1/2), the cleared difference
--       (g_1 - g_2)*(g_1 - g_3) - g_1*(2*g_1 - Z) equals g_2*g_3 identically,
--       and at the boundary 2*g_1 = Z (g_1 = 1/2), (g_1 - g_2)*(g_1 - g_3) = g_2*g_3!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.eto_to_gap_d3_identity_and_continuity` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L172-L181

theorem QuantumThermomajorization.eto_to_gap_d3_identity_and_continuity (g1 g2 g3 Z : Int)
    (hsum : g1 + g2 + g3 = Z) :
    (g1 - g2) * (g1 - g3) - g1 * (2 * g1 - Z) = g2 * g3 ∧
    (2 * g1 = Z → (g1 - g2) * (g1 - g3) = g2 * g3) := by sorry

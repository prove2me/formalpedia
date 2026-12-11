-- Prove2me | Theorems.hex_6d.hex_31.Thm_QuantumThermomajorization_eto_to_gap_peak_strict_ascent_d3_d4_d5
-- name    : QuantumThermomajorization.eto_to_gap_peak_strict_ascent_d3_d4_d5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:23:12.589407+00:00
-- url     : https://prove2.me/theorems/6d31dc32-ddf1-527c-b08b-82c1a2f28e63
-- title:
--   Eto to gap peak strict ascent d3 d4 d5: Theorem 10 (Thm 3.1c): Exact d = 4 peak 16/27 at g = (1/2, 1/6, 1/6, 1/6)
-- statement:
--   Theorem 10 (Thm 3.1c): Exact d = 4 peak 16/27 at g = (1/2, 1/6, 1/6, 1/6)
--       strictly exceeds the d = 3 peak 1/2 (32 > 27), and d = 5 peak 81/128 strictly
--       exceeds 16/27 (2187 > 2048), illustrating strict monotone ascent toward 2/e.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.eto_to_gap_peak_strict_ascent_d3_d4_d5` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L214-L226

theorem QuantumThermomajorization.eto_to_gap_peak_strict_ascent_d3_d4_d5 :
    -- d = 3 peak: 2*(1/2)^2 = 1/2
    -- d = 4 peak: 2*(2/3)^3 = 16/27
    -- d = 5 peak: 2*(3/4)^4 = 81/128
    (2 * 1 * 27 < 16 * 4) ∧
    (16 * 128 < 81 * 27) ∧
    (2 * (2 * 2 * 2) = 16) ∧
    (2 * (3 * 3 * 3 * 3) = 162) ∧
    (2 * 81 = 162) := by sorry

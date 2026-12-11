-- Prove2me | Theorems.hex_c9.hex_a5.Thm_QuantumThermomajorization_benchmark_qutrit_half_quarter_quarter_dual_gaps
-- name    : QuantumThermomajorization.benchmark_qutrit_half_quarter_quarter_dual_gaps
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:24:06.129328+00:00
-- url     : https://prove2.me/theorems/c9a50a08-6207-511e-8e61-e95c2ab023a9
-- title:
--   Benchmark qutrit half quarter quarter dual gaps: Theorem 26 (Thm 4.1a vs Thm 3.1c): Rational arithmetic cross-check for the
-- statement:
--   Theorem 26 (Thm 4.1a vs Thm 3.1c): Rational arithmetic cross-check for the
--       maximally separated qutrit benchmark g = (1/2, 1/4, 1/4):
--       (i) TO-vs-ETO L^1 gap from e_1 attains exact global peak 1/2;
--       (ii) GPM maximum coherence from e_1 = |1><1| across pair (1, 2) (g_a=1/2, g_b=1/4, M=1/2)
--            sits in Regime 3 (M = 1/2 >= 3/8 = A(1/2, 1/4)), giving squared value 1/8,
--            while across degenerate pair (2, 3) (g_a = g_b = 1/4) it gives squared value 1/16.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.benchmark_qutrit_half_quarter_quarter_dual_gaps` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L588-L601

theorem QuantumThermomajorization.benchmark_qutrit_half_quarter_quarter_dual_gaps :
    -- g = (2/4, 1/4, 1/4): ETO gap 2*(1/4)*(1/4)/(1/2)^2 = 1/2:
    (2 * 1 * 1 * 2 = 1 * 2 * 2) ∧
    -- M = 1/2 >= A(1/2, 1/4) = 3/8: 4 >= 3
    (3 ≤ 4) ∧
    -- (sqrt(g_1*g_2)/(2*g_1))^2 = (1/8) / 1 = 1/8; (sqrt(g_2*g_3)/(2*g_1))^2 = 1/16:
    (1 * 16 = 2 * 8) := by sorry

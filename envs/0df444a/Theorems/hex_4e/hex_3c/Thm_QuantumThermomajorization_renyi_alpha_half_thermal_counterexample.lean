-- Prove2me | Theorems.hex_4e.hex_3c.Thm_QuantumThermomajorization_renyi_alpha_half_thermal_counterexample
-- name    : QuantumThermomajorization.renyi_alpha_half_thermal_counterexample
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:24:00.148934+00:00
-- url     : https://prove2.me/theorems/4e3cd022-6286-5754-9680-60788175e205
-- title:
--   Renyi alpha half thermal counterexample: Theorem 25 (Thm 5.1b): Rational arithmetic cross-check for the alpha = 1/2
-- statement:
--   Theorem 25 (Thm 5.1b): Rational arithmetic cross-check for the alpha = 1/2
--       counterexample on d = 2, g = (4/5, 1/5), p = (1/5, 4/5), q = (1, 0):
--       P_max^{(g)}(p -> q) = L_g(p)(4/5) = 19/20 > 16/20 = 4/5 = (sum sqrt(p_i g_i) / sum sqrt(q_i g_i))^2
--       (full Lorenz and Renyi evaluation is verified in SymPy).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.renyi_alpha_half_thermal_counterexample` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L578-L586

theorem QuantumThermomajorization.renyi_alpha_half_thermal_counterexample :
    (4 * 4 + 3 * 1 = 19) ∧
    (16 < 19) ∧
    (4 * 20 = 5 * 16) := by sorry

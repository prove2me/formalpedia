-- Prove2me | Theorems.hex_9a.hex_c0.Thm_QuantumThermomajorization_eto_subset_polytope_core_invariance
-- name    : QuantumThermomajorization.eto_subset_polytope_core_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:22:54.862772+00:00
-- url     : https://prove2.me/theorems/9ac04501-df33-5fb4-8a1c-8e55483c2bd1
-- title:
--   Eto subset polytope core invariance: Theorem 6 (Thm 3.1a): Core algebraic invariance identity of the Subset-Product
-- statement:
--   Theorem 6 (Thm 3.1a): Core algebraic invariance identity of the Subset-Product
--       Polytope M_d(g) under EVERY 2-level beta-swap T_{ik} (2 <= i < k <= d, g_i >= g_k):
--       for a_i = gi / g1 >= a_k = gk / g1 > 0, the cleared-denominator difference
--       (g1 - gk)*(g1 - gi + gk) - g1*(g1 - gi) equals gk*(gi - gk) >= 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.eto_subset_polytope_core_invariance` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L146-L158

theorem QuantumThermomajorization.eto_subset_polytope_core_invariance (g1 gi gk : Int)
    (hgk : 0 < gk) (hik : gk ≤ gi) (hi1 : gi ≤ g1) :
    (g1 - gk) * (g1 - gi + gk) - g1 * (g1 - gi) = gk * (gi - gk) ∧
    0 ≤ gk * (gi - gk) ∧
    g1 * (g1 - gi) ≤ (g1 - gk) * (g1 - gi + gk) ∧
    0 ≤ g1 - gi := by sorry

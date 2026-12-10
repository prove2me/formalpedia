-- Prove2me | Theorems.hex_95.hex_23.Thm_NeighbourlySimplicesUniqueness_k3_non_triangle_forced_122
-- name    : NeighbourlySimplicesUniqueness.k3_non_triangle_forced_122
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:33:12.492851+00:00
-- url     : https://prove2.me/theorems/952313f8-6b9d-5d2c-954d-a6613c668726
-- title:
--   K3 non triangle forced 122: ! ### 1. Exact `k = 3` (`g_3 = 6`) Uniqueness Arithmetic Core
-- statement:
--   ! ### 1. Exact `k = 3` (`g_3 = 6`) Uniqueness Arithmetic Core
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NeighbourlySimplicesUniqueness.k3_non_triangle_forced_122` from `lean/NeighbourlySimplicesUniqueness.lean` (`ARR-2026-5K2FZXY7FQ8VG84X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Uniqueness of Extremal Neighbourly Codes G_k (2 <= k <= 7), Unconditional Simplex and Based-Family Bounds (S_4 <= 23, b_4 <= 11), Sharp k = 8 Dich", AIRR.SCIENCE record ARR-2026-5K2FZXY7FQ8VG84X, https://airr.science/papers/ARR-2026-5K2FZXY7FQ8VG84X/ (DOI: 10.5281/zenodo.24731706) — lean/NeighbourlySimplicesUniqueness.lean#L35-L38

theorem NeighbourlySimplicesUniqueness.k3_non_triangle_forced_122 (c1 c2 c3 : Nat)
    (h12 : c1 ≤ c2) (h23 : c2 ≤ c3) (hex : c1 + c2 ≥ 3) (hsum : c1 + c2 + c3 = 5) :
    c1 = 1 ∧ c2 = 2 ∧ c3 = 2 := by sorry

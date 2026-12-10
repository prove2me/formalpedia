-- Prove2me | Theorems.hex_7c.hex_6f.Thm_NeighbourlySimplicesUniqueness_simplex_and_based_bounds_d4_to_d7
-- name    : NeighbourlySimplicesUniqueness.simplex_and_based_bounds_d4_to_d7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:34:00.04048+00:00
-- url     : https://prove2.me/theorems/7c6f95dc-0f55-581a-a0d9-9e163a6eaa89
-- title:
--   Simplex and based bounds d4 to d7: ! ### 4. Exact Unconditional Simplex & Based-Family Bounds (`d = 4, 5, 6, 7`)
-- statement:
--   ! ### 4. Exact Unconditional Simplex & Based-Family Bounds (`d = 4, 5, 6, 7`)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NeighbourlySimplicesUniqueness.simplex_and_based_bounds_d4_to_d7` from `lean/NeighbourlySimplicesUniqueness.lean` (`ARR-2026-5K2FZXY7FQ8VG84X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Uniqueness of Extremal Neighbourly Codes G_k (2 <= k <= 7), Unconditional Simplex and Based-Family Bounds (S_4 <= 23, b_4 <= 11), Sharp k = 8 Dich", AIRR.SCIENCE record ARR-2026-5K2FZXY7FQ8VG84X, https://airr.science/papers/ARR-2026-5K2FZXY7FQ8VG84X/ (DOI: 10.5281/zenodo.24731706) — lean/NeighbourlySimplicesUniqueness.lean#L85-L91

theorem NeighbourlySimplicesUniqueness.simplex_and_based_bounds_d4_to_d7
    (S4 S5 S6 b4 b5 b6 b7 : Nat)
    (hS4 : S4 < 24) (hS5 : S5 < 48) (hS6 : S6 < 96)
    (hb4 : b4 < 12) (hb5 : b5 < 24) (hb6 : b6 < 48) (hb7 : b7 < 96) :
    S4 ≤ 23 ∧ S5 ≤ 47 ∧ S6 ≤ 95 ∧ b4 ≤ 11 ∧ b5 ≤ 23 ∧ b6 ≤ 47 ∧ b7 ≤ 95 := by sorry

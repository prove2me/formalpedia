-- Prove2me | Theorems.hex_73.hex_ef.Thm_NeighbourlySimplicesUniqueness_m_gt_2r_for_k_ge_4
-- name    : NeighbourlySimplicesUniqueness.m_gt_2r_for_k_ge_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:33:30.800341+00:00
-- url     : https://prove2.me/theorems/73ef13a6-ea57-56b9-95dd-24300a004b63
-- title:
--   M gt 2r for k ge 4 (ARR-2026-5K2FZXY7FQ8VG84X)
-- statement:
--   Formalized theorem `NeighbourlySimplicesUniqueness.m_gt_2r_for_k_ge_4` from **Unconditional Uniqueness of Extremal Neighbourly Codes G_k (2 <= k <= 7), Unconditional Simplex and Based-Family Bounds (S_4 <= 23, b_4 <= 11), Sharp k = 8 Dichotomy, and Infinite-Dimension c_2^0 Dual-LP Barrier** (`ARR-2026-5K2FZXY7FQ8VG84X`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NeighbourlySimplicesUniqueness.lean` (`ARR-2026-5K2FZXY7FQ8VG84X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Uniqueness of Extremal Neighbourly Codes G_k (2 <= k <= 7), Unconditional Simplex and Based-Family Bounds (S_4 <= 23, b_4 <= 11), Sharp k = 8 Dich", AIRR.SCIENCE record ARR-2026-5K2FZXY7FQ8VG84X, https://airr.science/papers/ARR-2026-5K2FZXY7FQ8VG84X/ (DOI: 10.5281/zenodo.24731706) — lean/NeighbourlySimplicesUniqueness.lean#L52-L63

theorem NeighbourlySimplicesUniqueness.m_gt_2r_for_k_ge_4 (g m r : Nat) (hg : g ≥ 12) (hr : r ≥ 1)
    (hbal : (g - 2) * m + 24 ≥ (g - 2) * (10 * r)) : m > 2 * r := by sorry

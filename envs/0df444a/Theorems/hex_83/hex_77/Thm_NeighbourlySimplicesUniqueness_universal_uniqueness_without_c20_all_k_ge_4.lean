-- Prove2me | Theorems.hex_83.hex_77.Thm_NeighbourlySimplicesUniqueness_universal_uniqueness_without_c20_all_k_ge_4
-- name    : NeighbourlySimplicesUniqueness.universal_uniqueness_without_c20_all_k_ge_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:34:18.507376+00:00
-- url     : https://prove2.me/theorems/83770b83-2d78-5772-8362-2b4b5b7085b2
-- title:
--   Universal uniqueness without c20 all k ge 4: **Theorem 4(b) (Universal Uniqueness of `G_k` for ALL `k >= 4` Absent `c_2^0` Gadgets):**
-- statement:
--   **Theorem 4(b) (Universal Uniqueness of `G_k` for ALL `k >= 4` Absent `c_2^0` Gadgets):**
--       At `n = 3 * Delta = g_k` (`g >= 12`), `24*n` cancels `72*Delta` identically, leaving
--       `(g - 2) * (60 * r - 36 * r2) <= 120`. For `g >= 12`, `r >= 1`, `r2 <= r`, this is impossible!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NeighbourlySimplicesUniqueness.universal_uniqueness_without_c20_all_k_ge_4` from `lean/NeighbourlySimplicesUniqueness.lean` (`ARR-2026-5K2FZXY7FQ8VG84X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Uniqueness of Extremal Neighbourly Codes G_k (2 <= k <= 7), Unconditional Simplex and Based-Family Bounds (S_4 <= 23, b_4 <= 11), Sharp k = 8 Dich", AIRR.SCIENCE record ARR-2026-5K2FZXY7FQ8VG84X, https://airr.science/papers/ARR-2026-5K2FZXY7FQ8VG84X/ (DOI: 10.5281/zenodo.24731706) — lean/NeighbourlySimplicesUniqueness.lean#L122-L130

theorem NeighbourlySimplicesUniqueness.universal_uniqueness_without_c20_all_k_ge_4
    (g r r2 : Nat) (hg : g ≥ 12) (hr : r ≥ 1) (hr2 : r2 ≤ r)
    (hpen : (g - 2) * (60 * r - 36 * r2) ≤ 120) : False := by sorry

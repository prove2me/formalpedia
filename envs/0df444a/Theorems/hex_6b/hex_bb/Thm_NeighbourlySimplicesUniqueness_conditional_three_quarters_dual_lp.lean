-- Prove2me | Theorems.hex_6b.hex_bb.Thm_NeighbourlySimplicesUniqueness_conditional_three_quarters_dual_lp
-- name    : NeighbourlySimplicesUniqueness.conditional_three_quarters_dual_lp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:34:12.815716+00:00
-- url     : https://prove2.me/theorems/6bbb168b-12af-5057-8a25-5c81a3d319b3
-- title:
--   Conditional three quarters dual lp: Corollary: With `c_2^0 = 0` and zero penalty (`n > g_k`), `r >= 1, r2 <= r` forces `n < 3 * Delta`
-- statement:
--   Corollary: With `c_2^0 = 0` and zero penalty (`n > g_k`), `r >= 1, r2 <= r` forces `n < 3 * Delta`
--       (Conjecture 2.1: `M_k = (3/4)*2^k` for ALL `k >= 4`!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NeighbourlySimplicesUniqueness.conditional_three_quarters_dual_lp` from `lean/NeighbourlySimplicesUniqueness.lean` (`ARR-2026-5K2FZXY7FQ8VG84X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Uniqueness of Extremal Neighbourly Codes G_k (2 <= k <= 7), Unconditional Simplex and Based-Family Bounds (S_4 <= 23, b_4 <= 11), Sharp k = 8 Dich", AIRR.SCIENCE record ARR-2026-5K2FZXY7FQ8VG84X, https://airr.science/papers/ARR-2026-5K2FZXY7FQ8VG84X/ (DOI: 10.5281/zenodo.24731706) — lean/NeighbourlySimplicesUniqueness.lean#L113-L120

theorem NeighbourlySimplicesUniqueness.conditional_three_quarters_dual_lp
    (r r2 n Delta : Int)
    (hr : r ≥ 1) (hr2 : r2 ≤ r)
    (hmaster : 24 * n + 180 * r - 108 * r2 ≤ 72 * Delta) :
    n < 3 * Delta := by sorry

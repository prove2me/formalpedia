-- Prove2me | Theorems.hex_4e.hex_23.Thm_NeighbourlySimplicesUniqueness_k4_uniqueness_contradiction
-- name    : NeighbourlySimplicesUniqueness.k4_uniqueness_contradiction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:33:36.800828+00:00
-- url     : https://prove2.me/theorems/4e23cc24-5688-545f-a9fc-609b48dafb25
-- title:
--   K4 uniqueness contradiction: ! ### 3. Exact Penalized Uniqueness Contradictions for `k = 4, 5, 6, 7`
-- statement:
--   ! ### 3. Exact Penalized Uniqueness Contradictions for `k = 4, 5, 6, 7`
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NeighbourlySimplicesUniqueness.k4_uniqueness_contradiction` from `lean/NeighbourlySimplicesUniqueness.lean` (`ARR-2026-5K2FZXY7FQ8VG84X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Uniqueness of Extremal Neighbourly Codes G_k (2 <= k <= 7), Unconditional Simplex and Based-Family Bounds (S_4 <= 23, b_4 <= 11), Sharp k = 8 Dich", AIRR.SCIENCE record ARR-2026-5K2FZXY7FQ8VG84X, https://airr.science/papers/ARR-2026-5K2FZXY7FQ8VG84X/ (DOI: 10.5281/zenodo.24731706) — lean/NeighbourlySimplicesUniqueness.lean#L67-L69

theorem NeighbourlySimplicesUniqueness.k4_uniqueness_contradiction (r : Nat) (hr : r ≥ 1)
    (hbal : 10 * (12 + 24 * r) ≤ 10 * 24 + 48) : False := by sorry

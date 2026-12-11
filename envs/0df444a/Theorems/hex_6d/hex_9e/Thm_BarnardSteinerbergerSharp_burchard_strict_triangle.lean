-- Prove2me | Theorems.hex_6d.hex_9e.Thm_BarnardSteinerbergerSharp_burchard_strict_triangle
-- name    : BarnardSteinerbergerSharp.burchard_strict_triangle
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:45:34.85649+00:00
-- url     : https://prove2.me/theorems/6d9e1b72-535d-59a4-ac7f-fd7b4983e33a
-- title:
--   Burchard strict triangle
-- statement:
--   When 2a* > 1 (represented as L_max > W with W = 1): For ANY level-set length l2 with 0 < l2 <= L_max, choosing l1 in (W, min(L_max, W + l2)) satisfies all three strict triangle inequalities for (l1, l2, W):
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BarnardSteinerbergerSharp.burchard_strict_triangle` from `src/lean/BarnardSteinerbergerSharp.lean` (`ARR-2026-1SQ7QGZEHW9VC8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Resolution of Barnard-Steinerberger's L^1-L^2 Autocorrelation Inequality: Coupled Delay-Differential Extremizer, Global Optimality, and Uniqueness", AIRR.SCIENCE record ARR-2026-1SQ7QGZEHW9VC8EY, https://airr.science/papers/ARR-2026-1SQ7QGZEHW9VC8EY/ (DOI: 10.5281/zenodo.24993306) — src/lean/BarnardSteinerbergerSharp.lean#L401-L407

theorem BarnardSteinerbergerSharp.burchard_strict_triangle (W l1 l2 : Int)
    (hl1_gt_W : W < l1) (hl1_lt_sum : l1 < W + l2)
    (hl2_lt_sum : l2 < l1 + W) (_hl2_pos : 0 < l2) :
    W < l1 + l2 ∧ l2 < l1 + W ∧ l1 < l2 + W := by sorry

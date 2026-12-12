-- Prove2me | Theorems.hex_c0.hex_e3.Thm_UnconditionalPebbling_prop_4_3_split_budget_lt
-- name    : UnconditionalPebbling.prop_4_3_split_budget_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:54:53.212678+00:00
-- url     : https://prove2.me/theorems/c0e3e61f-6f50-51f9-b930-a08f16302f78
-- title:
--   Prop 4 3 split budget lt: **Proposition 4.3(a) (Exact Hub-Collapse Clearing Budget for Complete Split Graphs `S_{a,b}`):**
-- statement:
--   **Proposition 4.3(a) (Exact Hub-Collapse Clearing Budget for Complete Split Graphs `S_{a,b}`):**
--       When `|c| ≥ max (a + b + 1) (3 * b + 1)`:
--       - If `s_K < s_I ≤ b`, hub `h` receives `c'(h) ≥ (s_I - s_K) + 1`, sufficient to clear all
--         `s_I - s_K` clusters (one alternating domino cluster `S_K ∪ (s_K + 1 vertices of S_I)` plus
--         `s_I - s_K - 1` singletons in `S_I`);
--       - If `s_K ≥ s_I` and `s_K ≥ 1`, choosing `h = argmax_{u ∈ K} c(u)` forces `c(h) ≥ 1`,
--         so `c'(h) ≥ 2`, sufficient to clear the single alternating domino cluster `S_K ∪ S_I`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnconditionalPebbling.prop_4_3_split_budget_lt` from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L1281-L1292

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.prop_4_3_split_budget_lt (b c_h c_h' tot s_K s_I : Nat)
    (htot : 3 * b + 1 ≤ tot) (hsI : s_I ≤ b) (hlt : s_K < s_I)
    (hacc : 2 * c_h' = tot + c_h - s_K - s_I) :
    (s_I - s_K) + 1 ≤ c_h' := by sorry

-- Prove2me | Theorems.hex_6e.hex_ea.Thm_UnconditionalPebbling_prop_4_3_split_perfect_iff
-- name    : UnconditionalPebbling.prop_4_3_split_perfect_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:55:10.602411+00:00
-- url     : https://prove2.me/theorems/6eea63a2-7b13-59d6-a463-57bd56c4996d
-- title:
--   Prop 4 3 split perfect iff: **Proposition 4.3(b) (Exact Perfect-Pebblability Dichotomy for `S_{a,b}`):**
-- statement:
--   **Proposition 4.3(b) (Exact Perfect-Pebblability Dichotomy for `S_{a,b}`):**
--       For all `a ≥ 2, b ≥ 2`, `max (a + b + 1) (3 * b + 1) = a + b + 1 ↔ 2 * b ≤ a`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnconditionalPebbling.prop_4_3_split_perfect_iff` from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L1300-L1306

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.prop_4_3_split_perfect_iff (a b : Nat) :
    Nat.max (a + b + 1) (3 * b + 1) = a + b + 1 ↔ 2 * b ≤ a := by sorry

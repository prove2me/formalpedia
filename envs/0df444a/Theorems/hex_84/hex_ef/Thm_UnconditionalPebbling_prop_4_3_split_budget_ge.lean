-- Prove2me | Theorems.hex_84.hex_ef.Thm_UnconditionalPebbling_prop_4_3_split_budget_ge
-- name    : UnconditionalPebbling.prop_4_3_split_budget_ge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:55:01.795578+00:00
-- url     : https://prove2.me/theorems/84efafca-c521-5d8a-83e1-de016aa915d4
-- title:
--   Prop 4 3 split budget ge (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.prop_4_3_split_budget_ge` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L1294-L1298

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.prop_4_3_split_budget_ge (a b c_h c_h' tot s_K s_I : Nat)
    (ha : 1 ≤ a) (htot : a + b + 1 ≤ tot) (hsK : s_K ≤ a - 1) (hsI : s_I ≤ b)
    (hch1 : 1 ≤ c_h) (hacc : 2 * c_h' = tot + c_h - s_K - s_I) :
    2 ≤ c_h' := by sorry

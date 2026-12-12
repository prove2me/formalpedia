-- Prove2me | Theorems.hex_72.hex_ac.Thm_UnconditionalPebbling_firstPos_spec
-- name    : UnconditionalPebbling.firstPos_spec
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:55:16.459145+00:00
-- url     : https://prove2.me/theorems/72ac3258-325f-5722-9cf0-53668b0f93e3
-- title:
--   First Pos spec (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.firstPos_spec` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L1389-L1425

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.firstPos_spec (k : Nat) (_hk : 1 ≤ k) (c : Config) (htot : 1 ≤ total k c) :
    firstPos k c < k ∧ 1 ≤ c (firstPos k c) ∧ ∀ i, i < firstPos k c → c i = 0 := by sorry

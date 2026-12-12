-- Prove2me | Theorems.hex_b7.hex_83.Thm_UnconditionalPebbling_total_of_stackedAt
-- name    : UnconditionalPebbling.total_of_stackedAt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:55:56.957046+00:00
-- url     : https://prove2.me/theorems/b783883e-e7dc-5a50-af86-ab86d1844247
-- title:
--   Total of stacked At (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.total_of_stackedAt` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L221-L228

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.total_of_stackedAt {n z : Nat} {c : Config} (hs : IsStackedAt n c z) :
    total n c = c z := by sorry

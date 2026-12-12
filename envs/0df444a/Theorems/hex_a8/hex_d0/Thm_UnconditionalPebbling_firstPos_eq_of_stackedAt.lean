-- Prove2me | Theorems.hex_a8.hex_d0.Thm_UnconditionalPebbling_firstPos_eq_of_stackedAt
-- name    : UnconditionalPebbling.firstPos_eq_of_stackedAt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:56:27.339519+00:00
-- url     : https://prove2.me/theorems/a8d03bdb-945a-5c2c-9c44-91e7d4159d63
-- title:
--   First Pos eq of stacked At (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.firstPos_eq_of_stackedAt` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L1427-L1436

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.firstPos_eq_of_stackedAt {k z : Nat} {c : Config} (hst : IsStackedAt k c z) :
    firstPos k c = z := by sorry

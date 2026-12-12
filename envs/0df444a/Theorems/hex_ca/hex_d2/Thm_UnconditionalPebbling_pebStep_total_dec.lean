-- Prove2me | Theorems.hex_ca.hex_d2.Thm_UnconditionalPebbling_pebStep_total_dec
-- name    : UnconditionalPebbling.pebStep_total_dec
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:56:03.550132+00:00
-- url     : https://prove2.me/theorems/cad22c82-57e6-5a01-871c-cb1e2aaa5a74
-- title:
--   Peb Step total dec (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.pebStep_total_dec` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L195-L200

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.pebStep_total_dec {n : Nat} {G : SimpleGraph n} {c c' : Config}
    (hs : PebStep G c c') : total n c' + 1 = total n c := by sorry

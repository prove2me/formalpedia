-- Prove2me | Theorems.hex_80.hex_85.Thm_UnconditionalPebbling_natSum_single
-- name    : UnconditionalPebbling.natSum_single
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:55:30.500764+00:00
-- url     : https://prove2.me/theorems/8085abe1-4783-55fd-92f8-bc278121aa24
-- title:
--   Nat Sum single (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.natSum_single` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L60-L76

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.natSum_single (n j v : Nat) (hj : j < n) :
    natSum n (fun i => if i = j then v else 0) = v := by sorry

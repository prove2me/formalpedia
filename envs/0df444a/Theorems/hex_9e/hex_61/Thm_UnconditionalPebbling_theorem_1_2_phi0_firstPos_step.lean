-- Prove2me | Theorems.hex_9e.hex_61.Thm_UnconditionalPebbling_theorem_1_2_phi0_firstPos_step
-- name    : UnconditionalPebbling.theorem_1_2_phi0_firstPos_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:56:56.770853+00:00
-- url     : https://prove2.me/theorems/9e6128a1-f9c6-5b00-b3d3-0803568f4b99
-- title:
--   Theorem 1 2 phi0 first Pos step (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.theorem_1_2_phi0_firstPos_step` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L1438-L1503

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.theorem_1_2_phi0_firstPos_step {k : Nat} (hk : 1 ≤ k) {c c' : Config}
    (hs : PebStep (pathGraph k) c c') (htot' : 1 ≤ total k c') :
    phi0Scaled k c' + 3 * (2 ^ (k - 1) - 2 ^ (k - 1 - firstPos k c')) ≤
    phi0Scaled k c + 3 * (2 ^ (k - 1) - 2 ^ (k - 1 - firstPos k c)) := by sorry

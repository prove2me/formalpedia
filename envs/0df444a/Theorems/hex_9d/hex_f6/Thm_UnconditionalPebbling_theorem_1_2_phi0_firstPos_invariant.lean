-- Prove2me | Theorems.hex_9d.hex_f6.Thm_UnconditionalPebbling_theorem_1_2_phi0_firstPos_invariant
-- name    : UnconditionalPebbling.theorem_1_2_phi0_firstPos_invariant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:57:07.994736+00:00
-- url     : https://prove2.me/theorems/9df6cd11-b938-58f8-9d68-1cc5a0f364f0
-- title:
--   Theorem 1 2 phi0 first Pos invariant (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.theorem_1_2_phi0_firstPos_invariant` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L1505-L1513

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.theorem_1_2_phi0_firstPos_invariant {k : Nat} (hk : 1 ≤ k) {c c' : Config}
    (hr : PebReach (pathGraph k) c c') (htot' : 1 ≤ total k c') :
    phi0Scaled k c' + 3 * (2 ^ (k - 1) - 2 ^ (k - 1 - firstPos k c')) ≤
    phi0Scaled k c + 3 * (2 ^ (k - 1) - 2 ^ (k - 1 - firstPos k c)) := by sorry

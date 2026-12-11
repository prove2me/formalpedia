-- Prove2me | Theorems.hex_ca.hex_02.Thm_DiamondRigidity_gridLt_setCoord
-- name    : DiamondRigidity.gridLt_setCoord
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:39:28.536365+00:00
-- url     : https://prove2.me/theorems/ca02c3a0-77e8-5ee4-b6d0-c4f05e6f1120
-- title:
--   Grid Lt set Coord (ARR-2026-0SWCQ5PNK09H5T6T)
-- statement:
--   Formalized theorem `DiamondRigidity.gridLt_setCoord` from **Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids** (`ARR-2026-0SWCQ5PNK09H5T6T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L279-L285

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.gridLt_setCoord {n : Nat} (x : GridPt n) (i : Fin n) {r : Nat}
    (hr : x i < r) : (gridPoset n).lt x (setCoord x i r) := by sorry

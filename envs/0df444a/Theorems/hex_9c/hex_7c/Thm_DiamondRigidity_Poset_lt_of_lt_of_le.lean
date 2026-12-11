-- Prove2me | Theorems.hex_9c.hex_7c.Thm_DiamondRigidity_Poset_lt_of_lt_of_le
-- name    : DiamondRigidity.Poset.lt_of_lt_of_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:37:03.904631+00:00
-- url     : https://prove2.me/theorems/9c7cd8d7-21d5-59d8-af61-8c47e44c0ddd
-- title:
--   Lt of lt of le (ARR-2026-0SWCQ5PNK09H5T6T)
-- statement:
--   Formalized theorem `DiamondRigidity.Poset.lt_of_lt_of_le` from **Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids** (`ARR-2026-0SWCQ5PNK09H5T6T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L61-L65

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.Poset.lt_of_lt_of_le {α : Type} (P : Poset α) {x y z : α}
    (h1 : P.lt x y) (h2 : P.le y z) : P.lt x z := by sorry

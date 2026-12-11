-- Prove2me | Theorems.hex_50.hex_c6.Thm_DiamondRigidity_Poset_lt_of_le_of_lt
-- name    : DiamondRigidity.Poset.lt_of_le_of_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:36:52.308353+00:00
-- url     : https://prove2.me/theorems/50c6b766-1443-5653-bbab-73d58baeaad2
-- title:
--   Lt of le of lt (ARR-2026-0SWCQ5PNK09H5T6T)
-- statement:
--   Formalized theorem `DiamondRigidity.Poset.lt_of_le_of_lt` from **Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids** (`ARR-2026-0SWCQ5PNK09H5T6T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L55-L59

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.Poset.lt_of_le_of_lt {α : Type} (P : Poset α) {x y z : α}
    (h1 : P.le x y) (h2 : P.lt y z) : P.lt x z := by sorry

-- Prove2me | Theorems.hex_8d.hex_0e.Thm_DiamondRigidity_inGrid_rank_le
-- name    : DiamondRigidity.inGrid_rank_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:39:40.338249+00:00
-- url     : https://prove2.me/theorems/8d0e4a0b-b77f-547d-8a98-86851e7b5e75
-- title:
--   In Grid rank le (ARR-2026-0SWCQ5PNK09H5T6T)
-- statement:
--   Formalized theorem `DiamondRigidity.inGrid_rank_le` from **Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids** (`ARR-2026-0SWCQ5PNK09H5T6T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L352-L354

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.inGrid_rank_le {n : Nat} {dims : Fin n → Nat} {x : GridPt n}
    (hx : InGrid dims x) : sumFin n x ≤ sumFin n (fun i => dims i - 1) := by sorry

-- Prove2me | Theorems.hex_90.hex_c9.Thm_DiamondRigidity_sumFin_le_of_le
-- name    : DiamondRigidity.sumFin_le_of_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:37:56.396472+00:00
-- url     : https://prove2.me/theorems/90c93204-1f41-5e09-855e-daf20f3adfc3
-- title:
--   Sum Fin le of le (ARR-2026-0SWCQ5PNK09H5T6T)
-- statement:
--   Formalized theorem `DiamondRigidity.sumFin_le_of_le` from **Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids** (`ARR-2026-0SWCQ5PNK09H5T6T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L292-L302

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.sumFin_le_of_le : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g := by sorry

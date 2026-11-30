-- Prove2me | Theorems.hex_a5.hex_78.Thm_NRR_PowerDiagram_continuous_cell_area_weights
-- name    : NRR.PowerDiagram.continuous_cell_area_weights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:38:52.241664+00:00
-- url     : https://prove2.me/theorems/a57897e9-2acb-5991-b478-568fc75a7f9d
-- title:
--   Power Diagram: continuous cell area weights
-- statement:
--   **Fixed-site weight-continuity of the restricted power-cell area** (public wrapper).
--
--   For fixed sites `s` that are pairwise distinct from `s i` (`hs`), the restricted cell area
--   `w ↦ bodyCellArea K s w i` is continuous in the weights. This is a one-line renaming of the
--   proved theorem `continuous_bodyCellArea_weights`.
--
--   Only fixed-site continuity in the weights is exposed. Joint continuity in sites and weights is
--   not claimed, and the nondegeneracy hypothesis `hs` is necessary.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram.lean#L36-L40
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram.lean#L36-L40

import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_6d.hex_47.Def_NRR_PowerDiagram
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.continuous_cell_area_weights
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (i : Fin n)
    (hs : ∀ j, j ≠ i → s j ≠ s i) :
    Continuous fun w : Fin n → ℝ => bodyCellArea K s w i := by sorry

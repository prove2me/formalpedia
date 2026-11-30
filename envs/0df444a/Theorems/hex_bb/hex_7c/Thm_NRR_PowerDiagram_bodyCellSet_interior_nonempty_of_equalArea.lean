-- Prove2me | Theorems.hex_bb.hex_7c.Thm_NRR_PowerDiagram_bodyCellSet_interior_nonempty_of_equalArea
-- name    : NRR.PowerDiagram.bodyCellSet_interior_nonempty_of_equalArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:10:28.880131+00:00
-- url     : https://prove2.me/theorems/bb7ccd26-4a82-5314-a964-0192a38aa2e9
-- title:
--   Power Diagram: body Cell Set interior nonempty of equal Area
-- statement:
--   **Nonempty interior of an equal‑area restricted power cell.** With `0 < n` and
--   `0 < K.area`, if the weights are equal‑area then every restricted cell has nonempty interior.
--   Uses the theorem that a compact convex planar set with positive area has nonempty
--   interior.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerCellPositiveArea.lean#L47-L59
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerCellPositiveArea.lean#L47-L59

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.bodyCellSet_interior_nonempty_of_equalArea
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hn : 0 < n)
    (hK : 0 < K.area)
    (hw : EMP.IsEqualAreaWeight K s w)
    (i : Fin n) :
    (interior (PowerDiagram.bodyCellSet K s w i)).Nonempty := by sorry

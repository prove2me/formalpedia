-- Prove2me | Theorems.hex_97.hex_2a.Thm_NRR_PowerDiagram_bodyCellBody_carrier
-- name    : NRR.PowerDiagram.bodyCellBody_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:39:08.843989+00:00
-- url     : https://prove2.me/theorems/972a8ffa-f8a2-507c-9b49-d3308fceefbc
-- title:
--   Power Diagram: body Cell Body carrier
-- statement:
--   The carrier of `bodyCellBody` is the restricted cell set.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCells.lean#L78-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCells.lean#L78-L80

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.bodyCellBody_carrier (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) (hInt : (interior (bodyCellSet K s w i)).Nonempty) :
    (bodyCellBody K s w i hInt : Set Plane) = bodyCellSet K s w i := by sorry

attribute [defeq] NRR.PowerDiagram.bodyCellBody_carrier

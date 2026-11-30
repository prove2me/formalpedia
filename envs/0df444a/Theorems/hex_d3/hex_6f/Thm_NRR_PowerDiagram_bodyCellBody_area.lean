-- Prove2me | Theorems.hex_d3.hex_6f.Thm_NRR_PowerDiagram_bodyCellBody_area
-- name    : NRR.PowerDiagram.bodyCellBody_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:26:30.21944+00:00
-- url     : https://prove2.me/theorems/d36f2b72-ea06-57ed-a66f-148a04fe6b66
-- title:
--   Power Diagram: body Cell Body area
-- statement:
--   The area of the bundled restricted cell equals the set‑level `bodyCellArea`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCells.lean#L83-L85
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCells.lean#L83-L85

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.bodyCellBody_area (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) (hInt : (interior (bodyCellSet K s w i)).Nonempty) :
    (bodyCellBody K s w i hInt).area = bodyCellArea K s w i := by sorry

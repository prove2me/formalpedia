-- Prove2me | Theorems.hex_cd.hex_a4.Thm_NRR_PowerDiagram_bodyCellSet_subset_body
-- name    : NRR.PowerDiagram.bodyCellSet_subset_body
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:40:20.82021+00:00
-- url     : https://prove2.me/theorems/cda4330a-dcf6-5196-8510-1b6d14c74c62
-- title:
--   Power Diagram: body Cell Set subset body
-- statement:
--   A restricted power cell is contained in the body `K`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCells.lean#L49-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCells.lean#L49-L52

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.bodyCellSet_subset_body (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) :
    bodyCellSet K s w i ⊆ (K : Set Plane) := by sorry

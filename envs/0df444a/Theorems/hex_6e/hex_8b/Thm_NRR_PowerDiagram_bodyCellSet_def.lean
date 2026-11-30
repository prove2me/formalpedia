-- Prove2me | Theorems.hex_6e.hex_8b.Thm_NRR_PowerDiagram_bodyCellSet_def
-- name    : NRR.PowerDiagram.bodyCellSet_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:38:59.752544+00:00
-- url     : https://prove2.me/theorems/6e8be5f4-e444-5127-9d8c-1c1f2e257558
-- title:
--   Power Diagram: body Cell Set def
-- statement:
--   Definitional unfolding of `bodyCellSet`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCells.lean#L44-L46
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCells.lean#L44-L46

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.bodyCellSet_def (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) :
    bodyCellSet K s w i = (K : Set Plane) ∩ cell s w i := by sorry

attribute [defeq] NRR.PowerDiagram.bodyCellSet_def

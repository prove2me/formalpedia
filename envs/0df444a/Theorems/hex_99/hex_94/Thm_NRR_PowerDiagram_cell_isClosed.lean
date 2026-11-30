-- Prove2me | Theorems.hex_99.hex_94.Thm_NRR_PowerDiagram_cell_isClosed
-- name    : NRR.PowerDiagram.cell_isClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:21:16.464231+00:00
-- url     : https://prove2.me/theorems/9994d506-33dd-5e69-82cc-45c52e06eeb8
-- title:
--   Power Diagram: cell is Closed
-- statement:
--   Every power cell is closed: it is an intersection of closed half‑spaces.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellGeometry.lean#L32-L35
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellGeometry.lean#L32-L35

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.cell_isClosed (s : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) :
    IsClosed (cell s w i) := by sorry

-- Prove2me | Theorems.hex_9d.hex_27.Thm_NRR_PowerDiagram_cell_inter_null
-- name    : NRR.PowerDiagram.cell_inter_null
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:41:43.555524+00:00
-- url     : https://prove2.me/theorems/9d27e061-0814-4b4a-9edc-1843ef6fbdb0
-- title:
--   Power Diagram: cell inter null
-- statement:
--   Pairwise overlaps of distinct nondegenerate cells are Lebesgue‑null: the overlap lies in a
--   hyperplane with nonzero normal, which is null.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellOverlap.lean#L47-L50
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellOverlap.lean#L47-L50

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
set_option autoImplicit true
open NRR MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.cell_inter_null (s : Fin n → E2) (w : Fin n → ℝ) {i j : Fin n}
    (hij : sepNormal s i j ≠ 0) :
    volume (cell s w i ∩ cell s w j) = 0 := by sorry

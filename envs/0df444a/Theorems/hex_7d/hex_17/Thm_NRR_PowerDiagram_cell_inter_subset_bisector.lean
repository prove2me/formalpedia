-- Prove2me | Theorems.hex_7d.hex_17.Thm_NRR_PowerDiagram_cell_inter_subset_bisector
-- name    : NRR.PowerDiagram.cell_inter_subset_bisector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:27:07.646691+00:00
-- url     : https://prove2.me/theorems/7d17cc1c-d0ea-5902-8c8d-ac5663882b43
-- title:
--   Power Diagram: cell inter subset bisector
-- statement:
--   The overlap of the power cells of `i` and `j` is contained in the radical (bisector)
--   hyperplane `{x | ⟪sepNormal s i j, x⟫ = sepOffset s w i j}`: on the overlap the two power
--   distances are equal (each `≤` the other), which is exactly membership in the hyperplane.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellOverlap.lean#L37-L43
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellOverlap.lean#L37-L43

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

theorem NRR.PowerDiagram.cell_inter_subset_bisector (s : Fin n → E2) (w : Fin n → ℝ) {i j : Fin n} :
    cell s w i ∩ cell s w j ⊆
      {x : E2 | ⟪sepNormal s i j, x⟫ = sepOffset s w i j} := by sorry

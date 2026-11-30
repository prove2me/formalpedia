-- Prove2me | Theorems.hex_54.hex_31.Thm_NRR_PowerDiagram_bodyCellSet_subset_of_weightDifference_max
-- name    : NRR.PowerDiagram.bodyCellSet_subset_of_weightDifference_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:17:02.056241+00:00
-- url     : https://prove2.me/theorems/5431f2a5-d99b-50b4-8952-2f4430c4a98f
-- title:
--   Power Diagram: body Cell Set subset of weight Difference max
-- statement:
--   If `w' i - w i` is maximal among all coordinate differences, the `i`-th restricted power
--   cell for `w` is contained in the corresponding cell for `w'`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCellRigidity.lean#L31-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCellRigidity.lean#L31-L44

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_55.hex_cf.Def_NRR_EMP_EqualAreaWeightCellRigidity
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}
open NRR.PowerDiagram

theorem NRR.PowerDiagram.bodyCellSet_subset_of_weightDifference_max
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (w w' : Fin n → ℝ) (i : Fin n)
    (hmax : ∀ j, w' j - w j ≤ w' i - w i) :
    PowerDiagram.bodyCellSet K s w i ⊆ PowerDiagram.bodyCellSet K s w' i := by sorry

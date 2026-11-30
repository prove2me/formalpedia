-- Prove2me | Theorems.hex_4d.hex_5d.Thm_NRR_EMP_weightDifference_eq_of_equalArea
-- name    : NRR.EMP.weightDifference_eq_of_equalArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:20:21.755158+00:00
-- url     : https://prove2.me/theorems/4d5dd7f0-3d13-59e4-9d50-72b9d01fa223
-- title:
--   EMP: weight Difference eq of equal Area
-- statement:
--   For two equal-area weight vectors, all coordinate differences `w' i - w i` are equal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightMaxUnion.lean#L30-L191
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightMaxUnion.lean#L30-L191

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_55.hex_cf.Def_NRR_EMP_EqualAreaWeightCellRigidity
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_de.hex_91.Def_NRR_EMP_EqualAreaWeightMaxUnion
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.weightDifference_eq_of_equalArea
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    {w w' : Fin n → ℝ}
    (hw : EMP.IsEqualAreaWeight K s w)
    (hw' : EMP.IsEqualAreaWeight K s w') :
    ∀ i j, w' i - w i = w' j - w j := by sorry

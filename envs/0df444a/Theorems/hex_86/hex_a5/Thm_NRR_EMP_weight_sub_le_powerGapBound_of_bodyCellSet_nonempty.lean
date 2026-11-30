-- Prove2me | Theorems.hex_86.hex_a5.Thm_NRR_EMP_weight_sub_le_powerGapBound_of_bodyCellSet_nonempty
-- name    : NRR.EMP.weight_sub_le_powerGapBound_of_bodyCellSet_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:51:56.897162+00:00
-- url     : https://prove2.me/theorems/86a54836-6a72-43c7-8b7b-f7083ca5bb3a
-- title:
--   EMP: weight sub le power Gap Bound of body Cell Set nonempty
-- statement:
--   If the `i`-th restricted cell is nonempty, no other weight exceeds `w i` by more than the
--   uniform geometric gap bound.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L59-L81
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L59-L81

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry MeasureTheory
open NRR
open NRR.EMP
variable {n : Nat}

theorem NRR.EMP.weight_sub_le_powerGapBound_of_bodyCellSet_nonempty
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → Real)
    {i : Fin n}
    (hi : (PowerDiagram.bodyCellSet K s w i).Nonempty)
    (j : Fin n) :
    w j - w i ≤ powerGapBound K s := by sorry

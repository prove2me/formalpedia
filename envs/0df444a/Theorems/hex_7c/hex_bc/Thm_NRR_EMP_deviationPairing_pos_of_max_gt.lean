-- Prove2me | Theorems.hex_7c.hex_bc.Thm_NRR_EMP_deviationPairing_pos_of_max_gt
-- name    : NRR.EMP.deviationPairing_pos_of_max_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:02.173708+00:00
-- url     : https://prove2.me/theorems/7cbc48ef-4a10-54c8-8828-c268b18ede90
-- title:
--   EMP: deviation Pairing pos of max gt
-- statement:
--   In particular, once a maximal normalized weight exceeds the geometric gap bound, the
--   weight/deviation pairing is strictly positive.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L155-L165
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L155-L165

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

theorem NRR.EMP.deviationPairing_pos_of_max_gt
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (w : Fin n → Real) (hw : EMP.WeightNormalized w)
    (k : Fin n) (hk : ∀ i, w i ≤ w k)
    (hlarge : powerGapBound K s < w k) :
    0 < deviationPairing K s w := by sorry

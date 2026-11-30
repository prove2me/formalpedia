-- Prove2me | Theorems.hex_72.hex_7b.Thm_NRR_TopBottomSeparator_signedDistance_right_pos
-- name    : NRR.TopBottomSeparator.signedDistance_right_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:25.340945+00:00
-- url     : https://prove2.me/theorems/727befd2-dc00-54a6-a7be-1c05f91e58df
-- title:
--   Top Bottom Separator: signed Distance right pos
-- statement:
--   At the top boundary point the signed distance is strictly positive.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/SignedDistance.lean#L110-L113
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/SignedDistance.lean#L110-L113

import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [MetricSpace X] [Nonempty X]

theorem NRR.TopBottomSeparator.signedDistance_right_pos
    (S : TopBottomSeparator X) (x : X) :
    0 < S.signedDistance (x, SignedInterval.right) := by sorry

-- Prove2me | Theorems.hex_90.hex_20.Thm_NRR_TopBottomSeparator_signedDistance_left_neg
-- name    : NRR.TopBottomSeparator.signedDistance_left_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:23.331588+00:00
-- url     : https://prove2.me/theorems/90209a47-be34-5707-bbf9-d6a290800c64
-- title:
--   Top Bottom Separator: signed Distance left neg
-- statement:
--   At the bottom boundary point the signed distance is strictly negative.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/SignedDistance.lean#L104-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/SignedDistance.lean#L104-L107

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

theorem NRR.TopBottomSeparator.signedDistance_left_neg
    (S : TopBottomSeparator X) (x : X) :
    S.signedDistance (x, SignedInterval.left) < 0 := by sorry

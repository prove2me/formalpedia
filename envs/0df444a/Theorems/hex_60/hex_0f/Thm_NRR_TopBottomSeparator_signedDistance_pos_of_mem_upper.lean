-- Prove2me | Theorems.hex_60.hex_0f.Thm_NRR_TopBottomSeparator_signedDistance_pos_of_mem_upper
-- name    : NRR.TopBottomSeparator.signedDistance_pos_of_mem_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:23.251884+00:00
-- url     : https://prove2.me/theorems/600fe69b-1b77-519e-9cbf-99ff0fc1fb24
-- title:
--   Top Bottom Separator: signed Distance pos of mem upper
-- statement:
--   The signed distance is strictly positive on the upper region.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/SignedDistance.lean#L89-L101
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/SignedDistance.lean#L89-L101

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

theorem NRR.TopBottomSeparator.signedDistance_pos_of_mem_upper
    (S : TopBottomSeparator X)
    {z : X × SignedInterval}
    (hz : z ∈ S.upper) :
    0 < S.signedDistance z := by sorry

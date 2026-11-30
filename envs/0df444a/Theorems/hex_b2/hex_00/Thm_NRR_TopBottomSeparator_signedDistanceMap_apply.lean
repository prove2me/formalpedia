-- Prove2me | Theorems.hex_b2.hex_00.Thm_NRR_TopBottomSeparator_signedDistanceMap_apply
-- name    : NRR.TopBottomSeparator.signedDistanceMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:23.272508+00:00
-- url     : https://prove2.me/theorems/b20036f6-cd92-59e8-a1ad-5ab89fd93222
-- title:
--   Top Bottom Separator: signed Distance Map apply
-- statement:
--   The Top Bottom Separator construction uses the signed Distance Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/SignedDistance.lean#L159-L163
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/SignedDistance.lean#L159-L163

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

theorem NRR.TopBottomSeparator.signedDistanceMap_apply
    (S : TopBottomSeparator X)
    (z : X × SignedInterval) :
    S.signedDistanceMap z = S.signedDistance z := by sorry

attribute [defeq] NRR.TopBottomSeparator.signedDistanceMap_apply

-- Prove2me | Theorems.hex_4e.hex_9e.Thm_SphereOddDegree_SphereSuspensionTower_degreeSetup_orientation
-- name    : SphereOddDegree.SphereSuspensionTower.degreeSetup_orientation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:55:01.848138+00:00
-- url     : https://prove2.me/theorems/4e9e8653-afe2-51ee-959a-a30aff225a0e
-- title:
--   Sphere Suspension Tower: degree Setup orientation
-- statement:
--   The Sphere Suspension Tower construction uses the degree Setup orientation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L185-L187
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L185-L187

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.SphereSuspensionTower.degreeSetup_orientation (T : SphereSuspensionTower)
    (prism : SingularPrismOperator) :
    (T.degreeSetup prism).orientation = T.orientation := by sorry

attribute [defeq] SphereOddDegree.SphereSuspensionTower.degreeSetup_orientation

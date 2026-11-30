-- Prove2me | Theorems.hex_b4.hex_42.Thm_SphereOddDegree_SphereDegreeSetup_degree_id
-- name    : SphereOddDegree.SphereDegreeSetup.degree_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:38.916578+00:00
-- url     : https://prove2.me/theorems/b442a68e-f59a-5b12-8fb2-6c4be93d5b51
-- title:
--   Sphere Degree Setup: degree id
-- statement:
--   The degree of the identity map is `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L58-L60
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L58-L60

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_62.hex_66.Thm_SphereOddDegree_SphereOrientationPos_degree_id
import Theorems.hex_af.hex_20.Thm_SphereOddDegree_SphereOrientation_degree_id
attribute [local simp] SphereOddDegree.SphereOrientation.degree_id
attribute [local simp] SphereOddDegree.SphereOrientationPos.degree_id


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degree_id {n : ℕ} (hn : 1 ≤ n) :
    S.degree hn (ContinuousMap.id (Sphere n)) = 1 := by sorry

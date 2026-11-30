-- Prove2me | Theorems.hex_86.hex_c5.Thm_SphereOddDegree_degreePos_antipodal_eq_one_or_neg_one
-- name    : SphereOddDegree.degreePos_antipodal_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:35:30.528812+00:00
-- url     : https://prove2.me/theorems/86c591e1-a9ab-5276-ba0b-a3d80ef86043
-- title:
--   Sphere Odd Degree: degree Pos antipodal eq one or neg one
-- statement:
--   The degree of the antipodal map is `±1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L102-L105
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L102-L105

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreePos_antipodal_eq_one_or_neg_one (o : SphereOrientationPos) {n : ℕ}
    (hn : 1 ≤ n) :
    degreePos o hn (antipodal n) = 1 ∨ degreePos o hn (antipodal n) = -1 := by sorry

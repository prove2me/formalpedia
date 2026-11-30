-- Prove2me | Theorems.hex_ad.hex_be.Thm_SphereOddDegree_odd_degreePos_antipodal
-- name    : SphereOddDegree.odd_degreePos_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:35:32.873132+00:00
-- url     : https://prove2.me/theorems/adbeb31b-5745-53a4-a3cb-981e962b68b9
-- title:
--   Sphere Odd Degree: odd degree Pos antipodal
-- statement:
--   The degree of the antipodal map is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L108-L110
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L108-L110

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.odd_degreePos_antipodal (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n) :
    Odd (degreePos o hn (antipodal n)) := by sorry

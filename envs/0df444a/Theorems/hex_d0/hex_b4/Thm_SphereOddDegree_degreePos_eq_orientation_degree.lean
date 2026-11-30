-- Prove2me | Theorems.hex_d0.hex_b4.Thm_SphereOddDegree_degreePos_eq_orientation_degree
-- name    : SphereOddDegree.degreePos_eq_orientation_degree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:30:08.312062+00:00
-- url     : https://prove2.me/theorems/d0b4b46a-603c-5c32-9fe6-42bf83f86041
-- title:
--   Sphere Odd Degree: degree Pos eq orientation degree
-- statement:
--   **Agreement with `SphereOrientationPos.degree`.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L40-L42
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L40-L42

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreePos_eq_orientation_degree (o : SphereOrientationPos) {n : ℕ}
    (hn : 1 ≤ n) (f : C(Sphere n, Sphere n)) :
    degreePos o hn f = o.degree hn f := by sorry

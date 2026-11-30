-- Prove2me | Theorems.hex_5b.hex_54.Thm_SphereOddDegree_degreePos_homeomorph_eq_one_or_neg_one
-- name    : SphereOddDegree.degreePos_homeomorph_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:38:54.894294+00:00
-- url     : https://prove2.me/theorems/5b540b13-dda0-40ff-8f40-4c8946e55192
-- title:
--   Sphere Odd Degree: degree Pos homeomorph eq one or neg one
-- statement:
--   The degree of a self-homeomorphism is `±1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L89-L93
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L89-L93

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreePos_homeomorph_eq_one_or_neg_one (o : SphereOrientationPos) {n : ℕ}
    (hn : 1 ≤ n) (h : Sphere n ≃ₜ Sphere n) :
    degreePos o hn (h : C(Sphere n, Sphere n)) = 1
      ∨ degreePos o hn (h : C(Sphere n, Sphere n)) = -1 := by sorry

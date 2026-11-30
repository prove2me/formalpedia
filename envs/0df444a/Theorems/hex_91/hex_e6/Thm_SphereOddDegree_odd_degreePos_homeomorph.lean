-- Prove2me | Theorems.hex_91.hex_e6.Thm_SphereOddDegree_odd_degreePos_homeomorph
-- name    : SphereOddDegree.odd_degreePos_homeomorph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:35:23.92133+00:00
-- url     : https://prove2.me/theorems/91e6844a-0dd6-5c90-99b5-7e7a117c6e9d
-- title:
--   Sphere Odd Degree: odd degree Pos homeomorph
-- statement:
--   The degree of a self-homeomorphism is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L96-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L96-L99

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.odd_degreePos_homeomorph (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (h : Sphere n ≃ₜ Sphere n) :
    Odd (degreePos o hn (h : C(Sphere n, Sphere n))) := by sorry

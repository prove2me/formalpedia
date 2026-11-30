-- Prove2me | Theorems.hex_66.hex_c5.Thm_SphereOddDegree_SphereDegreeSetup_odd_degree_homeomorph
-- name    : SphereOddDegree.SphereDegreeSetup.odd_degree_homeomorph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:41:00.797501+00:00
-- url     : https://prove2.me/theorems/66c5c267-c369-5d1c-9764-3cbdaf24da4d
-- title:
--   Sphere Degree Setup: odd degree homeomorph
-- statement:
--   The degree of a self-homeomorphism is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L139-L141
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L139-L141

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_0d.hex_8c.Thm_SphereOddDegree_SphereOrientation_odd_degree_homeomorph

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.odd_degree_homeomorph {n : ℕ} (hn : 1 ≤ n) (h : Sphere n ≃ₜ Sphere n) :
    Odd (S.degree hn (h : C(Sphere n, Sphere n))) := by sorry

-- Prove2me | Theorems.hex_57.hex_b6.Thm_SphereOddDegree_SphereDegreeSetup_degree_homeomorph_eq_one_or_neg_one
-- name    : SphereOddDegree.SphereDegreeSetup.degree_homeomorph_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:37:27.982664+00:00
-- url     : https://prove2.me/theorems/57b6a4cc-8264-5037-9299-5d6a1d496875
-- title:
--   Sphere Degree Setup: degree homeomorph eq one or neg one
-- statement:
--   The degree of a self-homeomorphism is `±1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L132-L136
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L132-L136

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_64.hex_9d.Thm_SphereOddDegree_SphereOrientation_degree_homeomorph_eq_one_or_neg_one

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degree_homeomorph_eq_one_or_neg_one {n : ℕ} (hn : 1 ≤ n)
    (h : Sphere n ≃ₜ Sphere n) :
    S.degree hn (h : C(Sphere n, Sphere n)) = 1
      ∨ S.degree hn (h : C(Sphere n, Sphere n)) = -1 := by sorry

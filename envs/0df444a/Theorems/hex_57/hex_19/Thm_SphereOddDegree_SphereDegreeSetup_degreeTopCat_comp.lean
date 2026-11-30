-- Prove2me | Theorems.hex_57.hex_19.Thm_SphereOddDegree_SphereDegreeSetup_degreeTopCat_comp
-- name    : SphereOddDegree.SphereDegreeSetup.degreeTopCat_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:30.27153+00:00
-- url     : https://prove2.me/theorems/5719d470-411e-4e95-b218-86f0cb83e162
-- title:
--   Sphere Degree Setup: degree Top Cat comp
-- statement:
--   The `TopCat`-degree is multiplicative under categorical composition (the
--   factors reverse, as for `degreeOfIsoTop_comp`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L106-L109
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L106-L109

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degreeTopCat_comp {n : ℕ} (hn : 1 ≤ n)
    (g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    S.degreeTopCat hn (g ≫ h) = S.degreeTopCat hn h * S.degreeTopCat hn g := by sorry

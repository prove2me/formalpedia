-- Prove2me | Theorems.hex_90.hex_af.Thm_SphereOddDegree_SphereDegreeSetup_degree_well_defined
-- name    : SphereOddDegree.SphereDegreeSetup.degree_well_defined
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:56.706896+00:00
-- url     : https://prove2.me/theorems/90af0687-9fde-4f9c-bcf9-d456fe36e31a
-- title:
--   Sphere Degree Setup: degree well defined
-- statement:
--   **Choice independence.** Any two setups assign the same degree (the integer is
--   read off the intrinsic endomorphism ring, independent of the chosen
--   identification).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L70-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L70-L72

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_97.hex_35.Thm_SphereOddDegree_SphereOrientationPos_degree_well_defined
import Theorems.hex_bf.hex_1f.Thm_SphereOddDegree_SphereOrientation_degree_well_defined

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degree_well_defined (S' : SphereDegreeSetup) {n : ℕ} (hn : 1 ≤ n)
    (f : C(Sphere n, Sphere n)) : S.degree hn f = S'.degree hn f := by sorry

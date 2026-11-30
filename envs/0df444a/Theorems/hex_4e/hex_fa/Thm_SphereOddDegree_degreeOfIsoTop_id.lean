-- Prove2me | Theorems.hex_4e.hex_fa.Thm_SphereOddDegree_degreeOfIsoTop_id
-- name    : SphereOddDegree.degreeOfIsoTop_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:19:16.259826+00:00
-- url     : https://prove2.me/theorems/4efa7486-e100-53ea-a3e0-4d636593ada4
-- title:
--   Sphere Odd Degree: degree Of Iso Top id
-- statement:
--   The degree of the identity morphism is `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L35-L38
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L35-L38

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeOfIsoTop_id {n : ℕ} (e : SphereTopHomologyIso n) :
    degreeOfIsoTop e (𝟙 (TopCat.sphere.{0} n)) = 1 := by sorry

-- Prove2me | Theorems.hex_52.hex_3b.Thm_SphereOddDegree_degreeOfIso_antipodal_sq
-- name    : SphereOddDegree.degreeOfIso_antipodal_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:46:06.933409+00:00
-- url     : https://prove2.me/theorems/523b33fa-3eee-562f-9922-d61c76b70bc9
-- title:
--   Sphere Odd Degree: degree Of Iso antipodal sq
-- statement:
--   The square of the degree of the antipodal map is `1` (it is an involution).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L150-L153
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L150-L153

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_antipodal_sq {n : ℕ} (e : SphereTopHomologyIso n) :
    degreeOfIso e (antipodal n) * degreeOfIso e (antipodal n) = 1 := by sorry

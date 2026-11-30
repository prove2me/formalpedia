-- Prove2me | Theorems.hex_b3.hex_50.Thm_SphereOddDegree_isUnit_degreeOfIso_homeomorph
-- name    : SphereOddDegree.isUnit_degreeOfIso_homeomorph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:41:57.62461+00:00
-- url     : https://prove2.me/theorems/b350b939-e5db-5af5-9f81-d881e017d247
-- title:
--   Sphere Odd Degree: is Unit degree Of Iso homeomorph
-- statement:
--   The degree of a self-homeomorphism is a unit of `ℤ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L129-L132
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L129-L132

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.isUnit_degreeOfIso_homeomorph {n : ℕ} (e : SphereTopHomologyIso n)
    (h : Sphere n ≃ₜ Sphere n) :
    IsUnit (degreeOfIso e (h : C(Sphere n, Sphere n))) := by sorry

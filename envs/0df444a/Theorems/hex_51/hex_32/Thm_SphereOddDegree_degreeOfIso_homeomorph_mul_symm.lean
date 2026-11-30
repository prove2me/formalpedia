-- Prove2me | Theorems.hex_51.hex_32.Thm_SphereOddDegree_degreeOfIso_homeomorph_mul_symm
-- name    : SphereOddDegree.degreeOfIso_homeomorph_mul_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:41:50.078865+00:00
-- url     : https://prove2.me/theorems/513274c7-3393-41dd-bae9-3e69301bcfd7
-- title:
--   Sphere Odd Degree: degree Of Iso homeomorph mul symm
-- statement:
--   For a self-homeomorphism `h`, `degree h * degree h⁻¹ = 1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L118-L126
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L118-L126

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_homeomorph_mul_symm {n : ℕ} (e : SphereTopHomologyIso n)
    (h : Sphere n ≃ₜ Sphere n) :
    degreeOfIso e (h : C(Sphere n, Sphere n)) * degreeOfIso e (h.symm : C(Sphere n, Sphere n))
      = 1 := by sorry

-- Prove2me | Theorems.hex_cb.hex_46.Thm_SphereOddDegree_degreeOfIso_homeomorph_eq_one_or_neg_one
-- name    : SphereOddDegree.degreeOfIso_homeomorph_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:20:15.301409+00:00
-- url     : https://prove2.me/theorems/cb46a160-c337-4c4e-8df5-0e6b32693a39
-- title:
--   Sphere Odd Degree: degree Of Iso homeomorph eq one or neg one
-- statement:
--   **The degree of a self-homeomorphism is `±1`.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L135-L139
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L135-L139

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_homeomorph_eq_one_or_neg_one {n : ℕ} (e : SphereTopHomologyIso n)
    (h : Sphere n ≃ₜ Sphere n) :
    degreeOfIso e (h : C(Sphere n, Sphere n)) = 1
      ∨ degreeOfIso e (h : C(Sphere n, Sphere n)) = -1 := by sorry

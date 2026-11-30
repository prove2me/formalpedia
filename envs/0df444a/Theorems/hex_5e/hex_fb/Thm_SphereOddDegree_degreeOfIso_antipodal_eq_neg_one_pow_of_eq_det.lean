-- Prove2me | Theorems.hex_5e.hex_fb.Thm_SphereOddDegree_degreeOfIso_antipodal_eq_neg_one_pow_of_eq_det
-- name    : SphereOddDegree.degreeOfIso_antipodal_eq_neg_one_pow_of_eq_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:33:21.377829+00:00
-- url     : https://prove2.me/theorems/5efb0276-b3dc-5c52-9e89-4bd2ab492e08
-- title:
--   Sphere Odd Degree: degree Of Iso antipodal eq neg one pow of eq det
-- statement:
--   **Conditional antipodal-degree theorem.** *If* the degree of the antipodal
--   map equals the determinant of its ambient linear map (`DegreeEqAmbientDet`), *then*
--   `degree (antipodal n) = (-1)^(n+1)`. The proof simply rewrites with the genuine
--   ambient determinant fact `det_ambientNeg`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L92-L96
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L92-L96

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_antipodal_eq_neg_one_pow_of_eq_det {n : ℕ}
    (e : SphereTopHomologyIso n) (h : DegreeEqAmbientDet e) :
    degreeOfIso e (antipodal n) = (-1) ^ (n + 1) := by sorry

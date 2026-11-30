-- Prove2me | Theorems.hex_6a.hex_a2.Thm_SphereOddDegree_SphereOrientation_degree_antipodal_eq_one_or_neg_one
-- name    : SphereOddDegree.SphereOrientation.degree_antipodal_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:47:20.554371+00:00
-- url     : https://prove2.me/theorems/6aa2cfe0-ca8d-51e8-9483-640980f65bed
-- title:
--   Sphere Orientation: degree antipodal eq one or neg one
-- statement:
--   The degree of the antipodal map is `±1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L187-L189
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L187-L189

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_antipodal_eq_one_or_neg_one (n : ℕ) :
    o.degree (antipodal n) = 1 ∨ o.degree (antipodal n) = -1 := by sorry

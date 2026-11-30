-- Prove2me | Theorems.hex_64.hex_9d.Thm_SphereOddDegree_SphereOrientation_degree_homeomorph_eq_one_or_neg_one
-- name    : SphereOddDegree.SphereOrientation.degree_homeomorph_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:46:30.474061+00:00
-- url     : https://prove2.me/theorems/649d368e-5adf-5f2e-a8e6-d9e423a0a6eb
-- title:
--   Sphere Orientation: degree homeomorph eq one or neg one
-- statement:
--   The degree of a self-homeomorphism is `±1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L176-L179
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L176-L179

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_homeomorph_eq_one_or_neg_one {n : ℕ} (h : Sphere n ≃ₜ Sphere n) :
    o.degree (h : C(Sphere n, Sphere n)) = 1
      ∨ o.degree (h : C(Sphere n, Sphere n)) = -1 := by sorry

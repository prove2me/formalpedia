-- Prove2me | Theorems.hex_af.hex_20.Thm_SphereOddDegree_SphereOrientation_degree_id
-- name    : SphereOddDegree.SphereOrientation.degree_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:12:31.563904+00:00
-- url     : https://prove2.me/theorems/af2036b1-7f28-52d1-b23d-677b284d5e4d
-- title:
--   Sphere Orientation: degree id
-- statement:
--   The degree of the identity map is `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomology.lean#L116-L117
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomology.lean#L116-L117

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional
import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_id (n : ℕ) : o.degree (ContinuousMap.id (Sphere n)) = 1 := by sorry

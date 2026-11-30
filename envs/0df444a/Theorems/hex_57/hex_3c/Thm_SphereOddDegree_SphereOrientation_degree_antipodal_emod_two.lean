-- Prove2me | Theorems.hex_57.hex_3c.Thm_SphereOddDegree_SphereOrientation_degree_antipodal_emod_two
-- name    : SphereOddDegree.SphereOrientation.degree_antipodal_emod_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:53.249265+00:00
-- url     : https://prove2.me/theorems/573c0240-0da2-4e50-a6a1-5693a9755149
-- title:
--   Sphere Orientation: degree antipodal emod two
-- statement:
--   The degree of the antipodal map is `≡ 1 (mod 2)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L109-L110
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L109-L110

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_antipodal_emod_two (n : ℕ) : o.degree (antipodal n) % 2 = 1 := by sorry

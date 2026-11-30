-- Prove2me | Theorems.hex_b4.hex_53.Thm_SphereOddDegree_SphereOrientation_odd_degree_antipodal
-- name    : SphereOddDegree.SphereOrientation.odd_degree_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:51:53.083586+00:00
-- url     : https://prove2.me/theorems/b4539216-4d49-50fe-b58e-45d9b9d26cb9
-- title:
--   Sphere Orientation: odd degree antipodal
-- statement:
--   The degree of the antipodal map is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L105-L106
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L105-L106

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.odd_degree_antipodal (n : ℕ) : Odd (o.degree (antipodal n)) := by sorry

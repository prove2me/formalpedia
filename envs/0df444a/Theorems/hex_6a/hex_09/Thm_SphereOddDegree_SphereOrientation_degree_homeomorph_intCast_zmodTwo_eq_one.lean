-- Prove2me | Theorems.hex_6a.hex_09.Thm_SphereOddDegree_SphereOrientation_degree_homeomorph_intCast_zmodTwo_eq_one
-- name    : SphereOddDegree.SphereOrientation.degree_homeomorph_intCast_zmodTwo_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:49:28.745313+00:00
-- url     : https://prove2.me/theorems/6a090647-07a6-510f-ac57-98f87332d695
-- title:
--   Sphere Orientation: degree homeomorph int Cast zmod Two eq one
-- statement:
--   The mod-2 degree of a self-homeomorphism is `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L190-L193
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L190-L193

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_homeomorph_intCast_zmodTwo_eq_one {n : ℕ}
    (h : Sphere n ≃ₜ Sphere n) :
    ((o.degree (h : C(Sphere n, Sphere n)) : ZMod 2)) = 1 := by sorry

-- Prove2me | Theorems.hex_89.hex_e4.Thm_SphereOddDegree_degreeMonoidHomTop_apply
-- name    : SphereOddDegree.degreeMonoidHomTop_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:33:47.600233+00:00
-- url     : https://prove2.me/theorems/89e4fa64-a3ba-4a86-beb2-dbb69bcb8579
-- title:
--   Sphere Odd Degree: degree Monoid Hom Top apply
-- statement:
--   `degreeMonoidHomTop` computes the `TopCat`-degree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L74-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L74-L76

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeMonoidHomTop_apply {n : ℕ} (e : SphereTopHomologyIso n)
    (g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    degreeMonoidHomTop e g = degreeOfIsoTop e g := by sorry

attribute [defeq] SphereOddDegree.degreeMonoidHomTop_apply

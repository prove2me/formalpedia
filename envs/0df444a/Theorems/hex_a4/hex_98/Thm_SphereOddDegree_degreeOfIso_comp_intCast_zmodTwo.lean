-- Prove2me | Theorems.hex_a4.hex_98.Thm_SphereOddDegree_degreeOfIso_comp_intCast_zmodTwo
-- name    : SphereOddDegree.degreeOfIso_comp_intCast_zmodTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:55:43.797137+00:00
-- url     : https://prove2.me/theorems/a498b31c-9d96-559e-bda1-0f89c3d60fd1
-- title:
--   Sphere Odd Degree: degree Of Iso comp int Cast zmod Two
-- statement:
--   **Multiplicativity of the mod-2 degree.** The reduction of the degree of a
--   composite is the product of the reductions. This descends `degreeOfIso_comp`
--   through the reduction ring hom.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L139-L143
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L139-L143

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_comp_intCast_zmodTwo {n : ℕ}
    (e : SphereTopHomologyIso n) (f g : C(Sphere n, Sphere n)) :
    ((degreeOfIso e (g.comp f) : ZMod 2))
      = (degreeOfIso e g : ZMod 2) * (degreeOfIso e f : ZMod 2) := by sorry

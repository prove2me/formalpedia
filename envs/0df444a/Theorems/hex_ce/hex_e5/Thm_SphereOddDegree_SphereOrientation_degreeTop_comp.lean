-- Prove2me | Theorems.hex_ce.hex_e5.Thm_SphereOddDegree_SphereOrientation_degreeTop_comp
-- name    : SphereOddDegree.SphereOrientation.degreeTop_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:36.556975+00:00
-- url     : https://prove2.me/theorems/cee5ffdd-e942-5b11-8ae0-6b9445067670
-- title:
--   Sphere Orientation: degree Top comp
-- statement:
--   The oriented `TopCat`-degree is multiplicative under categorical composition
--   (the factors reverse, as for `degreeOfIsoTop_comp`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L130-L133
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L130-L133

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degreeTop_comp {n : ℕ}
    (g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    o.degreeTop (g ≫ h) = o.degreeTop h * o.degreeTop g := by sorry

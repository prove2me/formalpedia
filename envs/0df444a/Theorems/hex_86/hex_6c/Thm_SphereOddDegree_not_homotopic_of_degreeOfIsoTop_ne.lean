-- Prove2me | Theorems.hex_86.hex_6c.Thm_SphereOddDegree_not_homotopic_of_degreeOfIsoTop_ne
-- name    : SphereOddDegree.not_homotopic_of_degreeOfIsoTop_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:28.184869+00:00
-- url     : https://prove2.me/theorems/866c8378-d540-413f-8f76-af624fc166e3
-- title:
--   Sphere Odd Degree: not homotopic of degree Of Iso Top ne
-- statement:
--   **Maps of different degree are not homotopic** (`TopCat.sphere n` form,
--   conditional on the prism operator).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L102-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L102-L107

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.not_homotopic_of_degreeOfIsoTop_ne (prism : SingularPrismOperator) {n : ℕ}
    (e : SphereTopHomologyIso n)
    {g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n}
    (hne : degreeOfIsoTop e g ≠ degreeOfIsoTop e h) :
    ¬ ContinuousMap.Homotopic g.hom h.hom := by sorry

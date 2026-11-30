-- Prove2me | Theorems.hex_c6.hex_07.Thm_SphereOddDegree_degreeOfIsoTop_eq_of_homotopic
-- name    : SphereOddDegree.degreeOfIsoTop_eq_of_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:25:44.128864+00:00
-- url     : https://prove2.me/theorems/c6077da7-77f6-5c25-93e7-90962545de44
-- title:
--   Sphere Odd Degree: degree Of Iso Top eq of homotopic
-- statement:
--   **Conditional homotopy invariance of the `TopCat`-degree.**
--
--   Assuming the prism operator, two self-morphisms `g, h` of `TopCat.sphere n` whose
--   underlying continuous maps are homotopic have equal `TopCat`-degree (relative to
--   any chosen identification `e : Hₙ(Sⁿ; ℤ) ≅ ℤ`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L52-L58
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L52-L58

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeOfIsoTop_eq_of_homotopic (prism : SingularPrismOperator) {n : ℕ}
    (e : SphereTopHomologyIso n)
    {g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n}
    (H : ContinuousMap.Homotopic g.hom h.hom) :
    degreeOfIsoTop e g = degreeOfIsoTop e h := by sorry

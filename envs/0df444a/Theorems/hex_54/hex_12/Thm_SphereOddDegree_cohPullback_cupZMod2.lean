-- Prove2me | Theorems.hex_54.hex_12.Thm_SphereOddDegree_cohPullback_cupZMod2
-- name    : SphereOddDegree.cohPullback_cupZMod2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:31:46.999939+00:00
-- url     : https://prove2.me/theorems/5412e0f1-16d6-589b-98d3-3f1b87347299
-- title:
--   Sphere Odd Degree: coh Pullback cup ZMod2
-- statement:
--   **Naturality of the cohomology cup product.** `f^*(a ⌣ b) = f^* a ⌣ f^* b`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L560-L568
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L560-L568

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem SphereOddDegree.cohPullback_cupZMod2 {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (a : cohomologyZMod2 Y p) (b : cohomologyZMod2 Y q) :
    (cohPullback f (p + q)).hom (cupZMod2 a b)
      = cupZMod2 ((cohPullback f p).hom a) ((cohPullback f q).hom b) := by sorry

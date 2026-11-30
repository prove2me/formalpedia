-- Prove2me | Theorems.hex_cb.hex_8e.Thm_SphereOddDegree_cocycleClass_classRepr
-- name    : SphereOddDegree.cocycleClass_classRepr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:49:04.810906+00:00
-- url     : https://prove2.me/theorems/cb8e59a1-f552-5843-9610-19c7061445a5
-- title:
--   Sphere Odd Degree: cocycle Class class Repr
-- statement:
--   The Sphere Odd Degree construction uses the cocycle Class class Repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L476-L481
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L476-L481

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem SphereOddDegree.cocycleClass_classRepr (X : TopCat.{0}) (n : ℕ) (a : cohomologyZMod2 X n) :
    cocycleClass X n (classRepr X n a) (classRepr_isCocycle X n a) = a := by sorry

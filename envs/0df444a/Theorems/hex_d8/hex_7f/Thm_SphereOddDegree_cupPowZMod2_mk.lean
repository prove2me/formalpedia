-- Prove2me | Theorems.hex_d8.hex_7f.Thm_SphereOddDegree_cupPowZMod2_mk
-- name    : SphereOddDegree.cupPowZMod2_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:17:39.309533+00:00
-- url     : https://prove2.me/theorems/d87f1f35-5e00-49ae-b658-21687c07be60
-- title:
--   Sphere Odd Degree: cup Pow ZMod2 mk
-- statement:
--   The cup power of the class of a degree-one cochain is the class of its cochain
--   power.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L606-L614
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L606-L614

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem SphereOddDegree.cupPowZMod2_mk {X : TopCat.{0}} (φ : singularCochainGroup (ZMod 2) X 1)
    (hφ : cochainCoboundary (ZMod 2) X 1 φ = 0) (n : ℕ) :
    cupPowZMod2 (cocycleClass X 1 φ hφ) n
      = cocycleClass X n (cochainPow φ n) (cochainPow_cocycle X φ hφ n) := by sorry

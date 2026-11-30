-- Prove2me | Theorems.hex_6f.hex_01.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionLinearMap_smul
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:02:51.14516+00:00
-- url     : https://prove2.me/theorems/6f01cf0e-3d04-415a-8ef7-0c4a0845feba
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Linear Map smul
-- statement:
--   Scalar compatibility of the degree-wise subdivision operator.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L193-L197
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L193-L197

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_smul (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (a : R) (c : singularChainGroup R X n) :
    (barycentricSubdivisionLinearMap R X n).hom (a • c)
      = a • (barycentricSubdivisionLinearMap R X n).hom c := by sorry

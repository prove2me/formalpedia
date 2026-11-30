-- Prove2me | Theorems.hex_8d.hex_ff.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionHomotopyLinearMap_apply_generator
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopyLinearMap_apply_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:37:35.964891+00:00
-- url     : https://prove2.me/theorems/8dff55e6-c62b-5cd3-b43f-f9ea6ec39707
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Homotopy Linear Map apply generator
-- statement:
--   The Affine Barycentric Subdivision construction uses the barycentric Subdivision Homotopy Linear Map apply generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyOperator.lean#L117-L122
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyOperator.lean#L117-L122

import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Mathlib
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopyLinearMap_apply_generator (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    (barycentricSubdivisionHomotopyLinearMap R X n).hom (chainGenerator R X n σ)
      = (singularChainMap R (TopCat.ofHom (singularSimplexAsContinuousMap X n σ)) (n + 1)).hom
          (barycentricHomotopyUniversal R n) := by sorry

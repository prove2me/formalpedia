-- Prove2me | Theorems.hex_bd.hex_73.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionHomotopyLinearMap_smul
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopyLinearMap_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:34:30.343464+00:00
-- url     : https://prove2.me/theorems/bd737338-69fa-5a35-bd4d-8fa217c74b25
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Homotopy Linear Map smul
-- statement:
--   The Affine Barycentric Subdivision construction uses the barycentric Subdivision Homotopy Linear Map smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyOperator.lean#L136-L140
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyOperator.lean#L136-L140

import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Mathlib
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopyLinearMap_smul (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (a : R) (c : singularChainGroup R X n) :
    (barycentricSubdivisionHomotopyLinearMap R X n).hom (a • c)
      = a • (barycentricSubdivisionHomotopyLinearMap R X n).hom c := by sorry

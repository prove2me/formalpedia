-- Prove2me | Theorems.hex_74.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_pushSimplex_continuousMap
-- name    : SphereOddDegree.AffineBarycentricSubdivision.pushSimplex_continuousMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:45:54.325186+00:00
-- url     : https://prove2.me/theorems/74e8877d-e5b7-5077-b8a0-4c1c47336237
-- title:
--   Affine Barycentric Subdivision: push Simplex continuous Map
-- statement:
--   The Affine Barycentric Subdivision construction uses the push Simplex continuous Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L23-L31
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L23-L31

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.pushSimplex_continuousMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (σ : singularSimplices X n) :
    singularSimplexAsContinuousMap Y n (pushSimplex f n σ)
      = (ConcreteCategory.hom f).comp (singularSimplexAsContinuousMap X n σ) := by sorry

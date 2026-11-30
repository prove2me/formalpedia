-- Prove2me | Theorems.hex_d1.hex_79.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionHomotopy_generator_boundary_formula
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopy_generator_boundary_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:36:48.229889+00:00
-- url     : https://prove2.me/theorems/d1793c1f-705b-5468-bce8-2cbc033a5abb
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Homotopy generator boundary formula
-- statement:
--   The Affine Barycentric Subdivision construction uses the barycentric Subdivision Homotopy generator boundary formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L327-L333
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L327-L333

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

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopy_generator_boundary_formula (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    (singularBoundary R X n).hom
        ((barycentricSubdivisionHomotopyLinearMap R X n).hom (chainGenerator R X n σ))
      + homotopyBoundaryTerm R X n (chainGenerator R X n σ)
    = chainGenerator R X n σ - (barycentricSubdivisionLinearMap R X n).hom (chainGenerator R X n σ) := by sorry

-- Prove2me | Theorems.hex_65.hex_62.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_boundary_zero
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularBoundary_boundary_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:03:10.857645+00:00
-- url     : https://prove2.me/theorems/6562fad9-76b6-54c3-b636-f527ffcda07e
-- title:
--   Affine Barycentric Subdivision: singular Boundary boundary zero
-- statement:
--   The Affine Barycentric Subdivision construction uses the singular Boundary boundary zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L35-L43
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L35-L43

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

theorem SphereOddDegree.AffineBarycentricSubdivision.singularBoundary_boundary_zero (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (c : singularChainGroup R X (n + 2)) :
    (singularBoundary R X n).hom ((singularBoundary R X (n + 1)).hom c) = 0 := by sorry

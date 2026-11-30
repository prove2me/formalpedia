-- Prove2me | Theorems.hex_76.hex_b4.Thm_SphereOddDegree_AffineBarycentricSubdivision_homotopyBoundaryTerm_zero
-- name    : SphereOddDegree.AffineBarycentricSubdivision.homotopyBoundaryTerm_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:46:01.614523+00:00
-- url     : https://prove2.me/theorems/76b424b1-46c5-5977-940f-ca35df909ade
-- title:
--   Affine Barycentric Subdivision: homotopy Boundary Term zero
-- statement:
--   The Affine Barycentric Subdivision construction uses the homotopy Boundary Term zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L177-L179
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L177-L179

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

theorem SphereOddDegree.AffineBarycentricSubdivision.homotopyBoundaryTerm_zero (R : Type) [CommRing R] (X : TopCat.{0})
    (c : singularChainGroup R X 0) :
    homotopyBoundaryTerm R X 0 c = 0 := by sorry

-- Prove2me | Theorems.hex_cc.hex_eb.Thm_SphereOddDegree_AffineBarycentricSubdivision_homotopyBoundaryTerm_succ
-- name    : SphereOddDegree.AffineBarycentricSubdivision.homotopyBoundaryTerm_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:44:50.442927+00:00
-- url     : https://prove2.me/theorems/cceba870-94e1-5259-8195-5cfd446094f2
-- title:
--   Affine Barycentric Subdivision: homotopy Boundary Term succ
-- statement:
--   The Affine Barycentric Subdivision construction uses the homotopy Boundary Term succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L171-L175
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L171-L175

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

theorem SphereOddDegree.AffineBarycentricSubdivision.homotopyBoundaryTerm_succ (R : Type) [CommRing R] (X : TopCat.{0}) (m : ℕ)
    (c : singularChainGroup R X (m+1)) :
    homotopyBoundaryTerm R X (m+1) c
      = (barycentricSubdivisionHomotopyLinearMap R X m).hom
          ((singularBoundary R X m).hom c) := by sorry

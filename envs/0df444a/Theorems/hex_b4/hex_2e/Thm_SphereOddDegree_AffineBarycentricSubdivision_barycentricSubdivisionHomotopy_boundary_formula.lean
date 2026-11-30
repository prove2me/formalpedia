-- Prove2me | Theorems.hex_b4.hex_2e.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionHomotopy_boundary_formula
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopy_boundary_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:45:49.517696+00:00
-- url     : https://prove2.me/theorems/b42e3cf6-ce47-57e8-8944-98ff4d498691
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Homotopy boundary formula
-- statement:
--   The Affine Barycentric Subdivision construction uses the barycentric Subdivision Homotopy boundary formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L199-L325
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L199-L325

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

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionHomotopy_boundary_formula (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (c : singularChainGroup R X n) :
    (singularBoundary R X n).hom
        ((barycentricSubdivisionHomotopyLinearMap R X n).hom c)
      + homotopyBoundaryTerm R X n c
    = c - (barycentricSubdivisionLinearMap R X n).hom c := by sorry

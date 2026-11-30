-- Prove2me | Theorems.hex_7b.hex_9f.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyBoundaryTerm_zero
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyBoundaryTerm_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:18.029402+00:00
-- url     : https://prove2.me/theorems/7b9f9dd9-4816-5170-ab97-bd4723df6a2a
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Iter Homotopy Boundary Term zero
-- statement:
--   The Affine Barycentric Subdivision construction uses the barycentric Subdivision Iter Homotopy Boundary Term zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L95-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L95-L97

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyBoundaryTerm_zero
    (R : Type) [CommRing R] (X : TopCat.{0}) (N : ℕ) (c : singularChainGroup R X 0) :
    barycentricSubdivisionIterHomotopyBoundaryTerm R X N 0 c = 0 := by sorry

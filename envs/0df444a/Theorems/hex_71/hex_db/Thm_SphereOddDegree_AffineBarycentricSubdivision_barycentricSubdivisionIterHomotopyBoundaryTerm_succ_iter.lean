-- Prove2me | Theorems.hex_71.hex_db.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyBoundaryTerm_succ_iter
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyBoundaryTerm_succ_iter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:16.079306+00:00
-- url     : https://prove2.me/theorems/71dba01d-fbee-5574-9788-cf446fdac0a3
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Iter Homotopy Boundary Term succ iter
-- statement:
--   **Recursion for the boundary term.** Increasing the iterate by one adds the
--   contribution `(sd^N)_n (H(∂ c))` from the one-step boundary term.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L107-L121
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L107-L121

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyBoundaryTerm_succ_iter
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) (c : singularChainGroup R X n) :
    barycentricSubdivisionIterHomotopyBoundaryTerm R X (N+1) n c
      = barycentricSubdivisionIterHomotopyBoundaryTerm R X N n c
        + barycentricSubdivisionIterLinearMap R X N n (homotopyBoundaryTerm R X n c) := by sorry

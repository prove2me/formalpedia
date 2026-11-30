-- Prove2me | Theorems.hex_b1.hex_27.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIter_boundary_formula
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIter_boundary_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:17.798851+00:00
-- url     : https://prove2.me/theorems/b1277bf1-dcba-5f68-b7d7-73af1d961204
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Iter boundary formula
-- statement:
--   **The iterated barycentric subdivision boundary formula.**
--
--   For every singular chain `c ∈ C_n(X; R)` and every `N`,
--   ```text
--   c - sd^N(c) = ∂ (H^(N) c) + H^(N)(∂ c),
--   ```
--   where `sd^N = barycentricSubdivisionIterLinearMap`, `H^(N) =
--   barycentricSubdivisionIterHomotopyLinearMap` is the explicit accumulated
--   homotopy, `∂ = singularBoundary`, and the term `H^(N)(∂ c)` is packaged degree-wise
--   as `barycentricSubdivisionIterHomotopyBoundaryTerm` (which is `H^(N)_{n-1}(∂_{n-1} c)`
--   in positive degree and `0` in degree `0`, matching the library's index convention
--   `∂ : C_{n+1} → C_n = singularBoundary R X n`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L157-L189
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L157-L189

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIter_boundary_formula
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ)
    (c : singularChainGroup R X n) :
    c - barycentricSubdivisionIterLinearMap R X N n c
      = (singularBoundary R X n).hom
          (barycentricSubdivisionIterHomotopyLinearMap R X N n c)
        + barycentricSubdivisionIterHomotopyBoundaryTerm R X N n c := by sorry

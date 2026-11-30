-- Prove2me | Theorems.hex_58.hex_4b.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivision_sub_id_is_boundary
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivision_sub_id_is_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:02:50.405153+00:00
-- url     : https://prove2.me/theorems/584b095a-06a0-58b4-84a7-0b35e2f489e4
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision sub id is boundary
-- statement:
--   **Chain-level boundary witness.**
--
--   The difference `sd(c) - c` is the (negative of the) chain-homotopy boundary
--   `∂ H(c) + H(∂ c)`. Concretely, with the library's index convention,
--   ```text
--   sd(c) - c = -(∂ H(c) + H(∂ c)),
--   ```
--   where `H(∂ c)` is `homotopyBoundaryTerm R X n c`. This is the explicit formula
--   needed later to show that a cycle and its subdivision represent the same homology
--   class.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionChainHomotopy.lean#L143-L155
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionChainHomotopy.lean#L143-L155

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Mathlib
import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivision_sub_id_is_boundary
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (c : singularChainGroup R X n) :
    (barycentricSubdivisionLinearMap R X n).hom c - c
      = -((singularBoundary R X n).hom
            ((barycentricSubdivisionHomotopyLinearMap R X n).hom c)
          + homotopyBoundaryTerm R X n c) := by sorry

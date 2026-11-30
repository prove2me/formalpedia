-- Prove2me | Theorems.hex_6b.hex_06.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIter_maps_smallChainSubmodule
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIter_maps_smallChainSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:05.535871+00:00
-- url     : https://prove2.me/theorems/6b06c3fb-4a02-4370-8e1b-f25901ad8fe3
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Iter maps small Chain Submodule
-- statement:
--   **Every iterate preserves small chains.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L47-L59
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L47-L59

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIter_maps_smallChainSubmodule (R : Type) [CommRing R]
    (𝒰 : OpenCoverData X) (N n : ℕ) :
    ∀ c ∈ smallChainSubmodule R X 𝒰 n,
      barycentricSubdivisionIterLinearMap R X N n c ∈ smallChainSubmodule R X 𝒰 n := by sorry

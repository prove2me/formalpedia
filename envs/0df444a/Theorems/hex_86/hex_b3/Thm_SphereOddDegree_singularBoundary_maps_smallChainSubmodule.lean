-- Prove2me | Theorems.hex_86.hex_b3.Thm_SphereOddDegree_singularBoundary_maps_smallChainSubmodule
-- name    : SphereOddDegree.singularBoundary_maps_smallChainSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:40:41.619844+00:00
-- url     : https://prove2.me/theorems/86b30013-04c8-5b40-9d9c-d57d467e9192
-- title:
--   Sphere Odd Degree: singular Boundary maps small Chain Submodule
-- statement:
--   **Boundary stability.** The singular boundary maps the submodule of small
--   `(n+1)`-chains into the submodule of small `n`-chains.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChains.lean#L83-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChains.lean#L83-L97

import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}

theorem SphereOddDegree.singularBoundary_maps_smallChainSubmodule
    {𝒰 : OpenCoverData X} (n : ℕ) :
    ∀ c ∈ smallChainSubmodule R X 𝒰 (n + 1),
      (singularBoundary R X n).hom c ∈ smallChainSubmodule R X 𝒰 n := by sorry

-- Prove2me | Theorems.hex_a6.hex_c8.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_coneLinearMap
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularBoundary_coneLinearMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:42:51.739545+00:00
-- url     : https://prove2.me/theorems/a6c875fb-4ed0-4ea2-aa7d-3bba65f13c6c
-- title:
--   Affine Barycentric Subdivision: singular Boundary cone Linear Map
-- statement:
--   The Affine Barycentric Subdivision construction uses the singular Boundary cone Linear Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L432-L460
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L432-L460

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Mathlib
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.singularBoundary_coneLinearMap (R : Type) [CommRing R] (n m : ℕ) (v : Delta n) :
    coneLinearMap R n (m + 1) v ≫ singularBoundary R (TopCat.of (Delta n)) (m + 1)
        + singularBoundary R (TopCat.of (Delta n)) m ≫ coneLinearMap R n m v
      = 𝟙 (singularChainGroup R (TopCat.of (Delta n)) (m + 1)) := by sorry

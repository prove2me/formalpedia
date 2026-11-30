-- Prove2me | Theorems.hex_4e.hex_d9.Thm_SphereOddDegree_AffineBarycentricSubdivision_coneLinearMap_generator
-- name    : SphereOddDegree.AffineBarycentricSubdivision.coneLinearMap_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:32:21.794575+00:00
-- url     : https://prove2.me/theorems/4ed972fd-bd7e-5f9c-90ca-2bd165716f0c
-- title:
--   Affine Barycentric Subdivision: cone Linear Map generator
-- statement:
--   The Affine Barycentric Subdivision construction uses the cone Linear Map generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L378-L388
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L378-L388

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

theorem SphereOddDegree.AffineBarycentricSubdivision.coneLinearMap_generator (R : Type) [CommRing R] (n k : ℕ) (v : Delta n)
    (σ : singularSimplices (TopCat.of (Delta n)) k) :
    (coneLinearMap R n k v).hom (chainGenerator R (TopCat.of (Delta n)) k σ)
      = coneGenerator R n k v σ := by sorry

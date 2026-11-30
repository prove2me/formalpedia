-- Prove2me | Theorems.hex_7a.hex_79.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_generator
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:36:43.953993+00:00
-- url     : https://prove2.me/theorems/7a79f403-ebfc-52c3-86ca-efb1fcb6de42
-- title:
--   Affine Barycentric Subdivision: singular Chain Map generator
-- statement:
--   The Affine Barycentric Subdivision construction uses the singular Chain Map generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyOperator.lean#L22-L37
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyOperator.lean#L22-L37

import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Mathlib
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_generator (R : Type) [CommRing R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) (σ : singularSimplices X n) :
    (singularChainMap R f n).hom (chainGenerator R X n σ)
      = chainGenerator R Y n (pushSimplex f n σ) := by sorry

-- Prove2me | Theorems.hex_61.hex_d5.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_barycentricSubdivision_generator
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_barycentricSubdivision_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:09:15.958057+00:00
-- url     : https://prove2.me/theorems/61d56085-669e-58c3-9798-1a2455314cab
-- title:
--   Affine Barycentric Subdivision: singular Chain Map barycentric Subdivision generator
-- statement:
--   The Affine Barycentric Subdivision construction uses the singular Chain Map barycentric Subdivision generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L97-L102
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L97-L102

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

theorem SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_barycentricSubdivision_generator (R : Type) [CommRing R]
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (σ : singularSimplices X n) :
    (singularChainMap R f n).hom (barycentricSubdivisionGenerator R X n σ)
      = barycentricSubdivisionGenerator R Y n (pushSimplex f n σ) := by sorry

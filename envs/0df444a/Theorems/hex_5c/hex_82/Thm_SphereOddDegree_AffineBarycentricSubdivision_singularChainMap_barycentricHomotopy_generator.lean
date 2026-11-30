-- Prove2me | Theorems.hex_5c.hex_82.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_barycentricHomotopy_generator
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_barycentricHomotopy_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:09:45.048132+00:00
-- url     : https://prove2.me/theorems/5c82487a-ccd7-5f05-b9ca-86359e6ec9c8
-- title:
--   Affine Barycentric Subdivision: singular Chain Map barycentric Homotopy generator
-- statement:
--   The Affine Barycentric Subdivision construction uses the singular Chain Map barycentric Homotopy generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L121-L130
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L121-L130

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

theorem SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_barycentricHomotopy_generator (R : Type) [CommRing R]
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (σ : singularSimplices X n) :
    (singularChainMap R f (n + 1)).hom
        ((barycentricSubdivisionHomotopyLinearMap R X n).hom (chainGenerator R X n σ))
      = (barycentricSubdivisionHomotopyLinearMap R Y n).hom
          (chainGenerator R Y n (pushSimplex f n σ)) := by sorry

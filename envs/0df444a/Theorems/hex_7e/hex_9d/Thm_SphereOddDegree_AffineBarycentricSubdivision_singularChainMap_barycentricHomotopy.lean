-- Prove2me | Theorems.hex_7e.hex_9d.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_barycentricHomotopy
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_barycentricHomotopy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:11:34.518353+00:00
-- url     : https://prove2.me/theorems/7e9d7bcd-e72c-4afa-9351-ffe035c75721
-- title:
--   Affine Barycentric Subdivision: singular Chain Map barycentric Homotopy
-- statement:
--   The Affine Barycentric Subdivision construction uses the singular Chain Map barycentric Homotopy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L132-L146
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L132-L146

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

theorem SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_barycentricHomotopy (R : Type) [CommRing R]
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (c : singularChainGroup R X n) :
    (singularChainMap R f (n + 1)).hom
        ((barycentricSubdivisionHomotopyLinearMap R X n).hom c)
      = (barycentricSubdivisionHomotopyLinearMap R Y n).hom ((singularChainMap R f n).hom c) := by sorry

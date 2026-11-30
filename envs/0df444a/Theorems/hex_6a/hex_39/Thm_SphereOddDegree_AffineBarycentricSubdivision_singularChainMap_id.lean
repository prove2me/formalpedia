-- Prove2me | Theorems.hex_6a.hex_39.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_id
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:34:29.426391+00:00
-- url     : https://prove2.me/theorems/6a39e761-39f8-5347-83dd-0cb702b8e032
-- title:
--   Affine Barycentric Subdivision: singular Chain Map id
-- statement:
--   The Affine Barycentric Subdivision construction uses the singular Chain Map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L14-L16
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L14-L16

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

theorem SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_id (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    singularChainMap R (𝟙 X) n = 𝟙 (singularChainGroup R X n) := by sorry

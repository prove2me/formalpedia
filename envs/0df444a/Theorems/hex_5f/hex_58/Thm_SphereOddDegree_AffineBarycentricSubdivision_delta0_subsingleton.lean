-- Prove2me | Theorems.hex_5f.hex_58.Thm_SphereOddDegree_AffineBarycentricSubdivision_delta0_subsingleton
-- name    : SphereOddDegree.AffineBarycentricSubdivision.delta0_subsingleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:44:39.19457+00:00
-- url     : https://prove2.me/theorems/5f580a0f-84f9-533a-b33b-a55590650a12
-- title:
--   Affine Barycentric Subdivision: delta0 subsingleton
-- statement:
--   The Affine Barycentric Subdivision construction uses the delta0 subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L47-L51
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L47-L51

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

theorem SphereOddDegree.AffineBarycentricSubdivision.delta0_subsingleton (a b : Delta 0) : a = b := by sorry

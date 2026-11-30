-- Prove2me | Theorems.hex_a3.hex_60.Thm_SphereOddDegree_AffineBarycentricSubdivision_coneTail_cofaceTop_succ
-- name    : SphereOddDegree.AffineBarycentricSubdivision.coneTail_cofaceTop_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:33:49.92317+00:00
-- url     : https://prove2.me/theorems/a360be94-ddb4-5bab-a2d2-473b07dd4243
-- title:
--   Affine Barycentric Subdivision: cone Tail coface Top succ
-- statement:
--   The Affine Barycentric Subdivision construction uses the cone Tail coface Top succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L189-L250
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L189-L250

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

theorem SphereOddDegree.AffineBarycentricSubdivision.coneTail_cofaceTop_succ {k : ℕ} (j : Fin (k + 1 + 1)) (y : Delta (k + 1))
    (hy : (y : Fin (k + 1 + 1) → ℝ) 0 ≠ 1) :
    coneTail (cofaceTop (k + 1) j.succ y) = cofaceTop k j (coneTail y) := by sorry

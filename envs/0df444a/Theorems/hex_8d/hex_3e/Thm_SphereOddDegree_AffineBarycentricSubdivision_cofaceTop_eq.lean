-- Prove2me | Theorems.hex_8d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_cofaceTop_eq
-- name    : SphereOddDegree.AffineBarycentricSubdivision.cofaceTop_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:25:58.806672+00:00
-- url     : https://prove2.me/theorems/8d3e0586-1777-535c-a65c-550403f66ce1
-- title:
--   Affine Barycentric Subdivision: coface Top eq
-- statement:
--   The topological realization of the coface morphism `δ k` is the affine coface
--   `cofaceTop n k`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L109-L115
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L109-L115

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.cofaceTop_eq (n : ℕ) (k : Fin (n + 2)) :
    (SimplexCategory.toTop₀.map (SimplexCategory.δ k)).hom = cofaceTop n k := by sorry

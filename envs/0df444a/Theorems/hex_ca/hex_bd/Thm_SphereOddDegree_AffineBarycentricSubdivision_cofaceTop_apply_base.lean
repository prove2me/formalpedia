-- Prove2me | Theorems.hex_ca.hex_bd.Thm_SphereOddDegree_AffineBarycentricSubdivision_cofaceTop_apply_base
-- name    : SphereOddDegree.AffineBarycentricSubdivision.cofaceTop_apply_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:25:21.744262+00:00
-- url     : https://prove2.me/theorems/cabda548-d22b-54f5-aa47-ec44063fe46b
-- title:
--   Affine Barycentric Subdivision: coface Top apply base
-- statement:
--   The `k`-coordinate of `cofaceTop n k y` is zero: the affine coface never hits
--   the deleted vertex `k`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L86-L92
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L86-L92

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

theorem SphereOddDegree.AffineBarycentricSubdivision.cofaceTop_apply_base (n : ℕ) (k : Fin (n + 2)) (y : Delta n) :
    (cofaceTop n k y : Fin (n + 2) → ℝ) k = 0 := by sorry

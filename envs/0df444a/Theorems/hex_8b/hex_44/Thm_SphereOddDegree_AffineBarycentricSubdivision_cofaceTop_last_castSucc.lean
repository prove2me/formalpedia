-- Prove2me | Theorems.hex_8b.hex_44.Thm_SphereOddDegree_AffineBarycentricSubdivision_cofaceTop_last_castSucc
-- name    : SphereOddDegree.AffineBarycentricSubdivision.cofaceTop_last_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:25:25.066569+00:00
-- url     : https://prove2.me/theorems/8b448c2a-0410-5d71-adf2-7747db4efede
-- title:
--   Affine Barycentric Subdivision: coface Top last cast Succ
-- statement:
--   The last coface `cofaceTop n (last)` is the standard `castSucc` inclusion:
--   its `castSucc t` coordinate is the `t` coordinate of `y`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L96-L105
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L96-L105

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

theorem SphereOddDegree.AffineBarycentricSubdivision.cofaceTop_last_castSucc (n : ℕ) (t : Fin (n + 1)) (y : Delta n) :
    (cofaceTop n (Fin.last (n + 1)) y : Fin (n + 2) → ℝ) (Fin.castSucc t) = y t := by sorry

-- Prove2me | Theorems.hex_93.hex_19.Thm_SphereOddDegree_AffineBarycentricSubdivision_castSucc_ne_succ_adjacent
-- name    : SphereOddDegree.AffineBarycentricSubdivision.castSucc_ne_succ_adjacent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:48:06.01081+00:00
-- url     : https://prove2.me/theorems/931906cd-8722-5b73-bffa-c8b7ac8be272
-- title:
--   Affine Barycentric Subdivision: cast Succ ne succ adjacent
-- statement:
--   The adjacent entries `i` and `i+1` in `Fin (n+2)` are distinct.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignAdjacentSwap.lean#L20-L24
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignAdjacentSwap.lean#L20-L24

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
set_option autoImplicit true
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.castSucc_ne_succ_adjacent {n : ℕ} (i : Fin (n + 1)) :
    Fin.castSucc i ≠ Fin.succ i := by sorry

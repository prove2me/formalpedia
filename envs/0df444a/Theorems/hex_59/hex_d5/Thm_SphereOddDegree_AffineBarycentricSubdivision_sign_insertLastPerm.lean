-- Prove2me | Theorems.hex_59.hex_d5.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_insertLastPerm
-- name    : SphereOddDegree.AffineBarycentricSubdivision.sign_insertLastPerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:19:16.76742+00:00
-- url     : https://prove2.me/theorems/59d556c8-8d48-52d5-a43e-5c25cfe67c84
-- title:
--   Affine Barycentric Subdivision: sign insert Last Perm
-- statement:
--   Sign of the insertion permutation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L90-L106
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L90-L106

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
set_option autoImplicit true
open scoped BigOperators
open Equiv Equiv.Perm
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.sign_insertLastPerm {n : ℕ} (j : Fin (n + 2)) :
    Equiv.Perm.sign (insertLastPerm j)
      = (-1 : ℤˣ) ^ (n + 1) * (-1 : ℤˣ) ^ j.val := by sorry

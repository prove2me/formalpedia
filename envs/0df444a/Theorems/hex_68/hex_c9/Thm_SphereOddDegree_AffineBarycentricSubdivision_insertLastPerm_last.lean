-- Prove2me | Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
-- name    : SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:43:30.023851+00:00
-- url     : https://prove2.me/theorems/68c998f4-8a0a-59fc-9df6-e9419eea89e3
-- title:
--   Affine Barycentric Subdivision: insert Last Perm last
-- statement:
--   The Affine Barycentric Subdivision construction uses the insert Last Perm last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L72-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L72-L80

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

theorem SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last {n : ℕ} (j : Fin (n + 2)) :
    insertLastPerm j (lastVertex n) = j := by sorry

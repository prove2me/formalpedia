-- Prove2me | Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
-- name    : SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:43:31.606175+00:00
-- url     : https://prove2.me/theorems/8b9c4363-2b82-56fa-9e23-8d40d894b020
-- title:
--   Affine Barycentric Subdivision: sign extend Last Perm
-- statement:
--   The Affine Barycentric Subdivision construction uses the sign extend Last Perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L51-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L51-L56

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

theorem SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm {n : ℕ}
    (ρ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm.sign (extendLastPerm ρ) = Equiv.Perm.sign ρ := by sorry

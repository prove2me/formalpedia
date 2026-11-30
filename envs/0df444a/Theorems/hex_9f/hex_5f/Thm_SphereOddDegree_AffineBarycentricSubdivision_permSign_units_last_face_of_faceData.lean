-- Prove2me | Theorems.hex_9f.hex_5f.Thm_SphereOddDegree_AffineBarycentricSubdivision_permSign_units_last_face_of_faceData
-- name    : SphereOddDegree.AffineBarycentricSubdivision.permSign_units_last_face_of_faceData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:49:27.938422+00:00
-- url     : https://prove2.me/theorems/9f5fb4ba-2b6d-44e4-a155-4e3fc1233340
-- title:
--   Affine Barycentric Subdivision: perm Sign units last face of face Data
-- statement:
--   Unit-valued last-face sign identity, in the face-data form used by the
--   last-face affine identity.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L136-L163
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L136-L163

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

theorem SphereOddDegree.AffineBarycentricSubdivision.permSign_units_last_face_of_faceData {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hj : j = π (lastVertex n))
    (hρ : ∀ t : Fin (n + 1), j.succAbove (ρ t) = π (Fin.castSucc t)) :
    ((-1 : ℤˣ) ^ (n + 1)) * Equiv.Perm.sign π
      = ((-1 : ℤˣ) ^ j.val) * Equiv.Perm.sign ρ := by sorry

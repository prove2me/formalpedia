-- Prove2me | Theorems.hex_95.hex_3f.Thm_SphereOddDegree_AffineBarycentricSubdivision_permSignCoeff_last_face_of_faceData
-- name    : SphereOddDegree.AffineBarycentricSubdivision.permSignCoeff_last_face_of_faceData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:19:43.507138+00:00
-- url     : https://prove2.me/theorems/953ff007-fe9f-5c6c-a820-5336545c63c7
-- title:
--   Affine Barycentric Subdivision: perm Sign Coeff last face of face Data
-- statement:
--   Coefficient-ring last-face sign identity. This is the version to use in the
--   barycentric subdivision boundary computation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L177-L188
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L177-L188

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

theorem SphereOddDegree.AffineBarycentricSubdivision.permSignCoeff_last_face_of_faceData (R : Type) [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hj : j = π (lastVertex n))
    (hρ : ∀ t : Fin (n + 1), j.succAbove (ρ t) = π (Fin.castSucc t)) :
    ((-1 : R) ^ (n + 1)) * permSignCoeff R π
      = ((-1 : R) ^ j.val) * permSignCoeff R ρ := by sorry

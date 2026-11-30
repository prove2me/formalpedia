-- Prove2me | Theorems.hex_d9.hex_94.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdiv_face_last_eq_boundary_subdiv_of_faceData
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdiv_face_last_eq_boundary_subdiv_of_faceData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:27:10.796257+00:00
-- url     : https://prove2.me/theorems/d9947955-141e-4f0c-aa67-61b2fef46cc9
-- title:
--   Affine Barycentric Subdivision: affine Subdiv face last eq boundary subdiv of face Data
-- statement:
--   The Affine Barycentric Subdivision construction uses the affine Subdiv face last eq boundary subdiv of face Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineLastFaceIdentity.lean#L77-L95
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineLastFaceIdentity.lean#L77-L95

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdiv_face_last_eq_boundary_subdiv_of_faceData {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2)))
    (ι : Fin (n + 1) → Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hιρ : ∀ t : Fin (n + 1), ι (ρ t) = π (Fin.castSucc t))
    (x : Delta (n + 1)) (y : Delta n)
    (hxlast : x ⟨n + 1, by omega⟩ = 0)
    (hy : ∀ k : Fin (n + 1), y k = x (Fin.castSucc k)) :
    affineSubdivMap (n + 1) π x
      = stdSimplex.map (S := ℝ) ι (affineSubdivMap n ρ y) := by sorry

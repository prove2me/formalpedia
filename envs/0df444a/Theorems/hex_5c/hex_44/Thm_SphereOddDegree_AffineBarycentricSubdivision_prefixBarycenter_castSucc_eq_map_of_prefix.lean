-- Prove2me | Theorems.hex_5c.hex_44.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_castSucc_eq_map_of_prefix
-- name    : SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_castSucc_eq_map_of_prefix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:25:58.922888+00:00
-- url     : https://prove2.me/theorems/5c442444-39d2-4d4d-95b0-49b780c86575
-- title:
--   Affine Barycentric Subdivision: prefix Barycenter cast Succ eq map of prefix
-- statement:
--   The Affine Barycentric Subdivision construction uses the prefix Barycenter cast Succ eq map of prefix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineLastFaceIdentity.lean#L47-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineLastFaceIdentity.lean#L47-L64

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

theorem SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_castSucc_eq_map_of_prefix {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2)))
    (ι : Fin (n + 1) → Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hιρ : ∀ t : Fin (n + 1), ι (ρ t) = π (Fin.castSucc t))
    (k : Fin (n + 1)) :
    prefixBarycenter (n + 1) π (Fin.castSucc k)
      = stdSimplex.map (S := ℝ) ι (prefixBarycenter n ρ k) := by sorry

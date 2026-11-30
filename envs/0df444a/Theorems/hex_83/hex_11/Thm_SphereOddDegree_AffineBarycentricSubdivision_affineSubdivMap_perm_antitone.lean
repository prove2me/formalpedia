-- Prove2me | Theorems.hex_83.hex_11.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_perm_antitone
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_antitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:41.617251+00:00
-- url     : https://prove2.me/theorems/83110515-1198-5f7f-8e54-31d66f78830b
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map perm antitone
-- statement:
--   Coordinates of a barycentric-subdivision image are nonincreasing in the permutation order.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L66-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L66-L80

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_antitone
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) {r s : Fin (n + 1)} (hrs : r <= s) :
    affineSubdivMap n pi x (pi s) <= affineSubdivMap n pi x (pi r) := by sorry

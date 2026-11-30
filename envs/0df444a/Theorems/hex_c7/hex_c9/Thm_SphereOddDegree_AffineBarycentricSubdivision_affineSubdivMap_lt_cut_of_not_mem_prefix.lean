-- Prove2me | Theorems.hex_c7.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_lt_cut_of_not_mem_prefix
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_lt_cut_of_not_mem_prefix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:40.535155+00:00
-- url     : https://prove2.me/theorems/c7c93092-b09b-4e04-b551-823f6ecd039a
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map lt cut of not mem prefix
-- statement:
--   The Affine Barycentric Subdivision construction uses the affine Subdiv Map lt cut of not mem prefix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L242-L258
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L242-L258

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_lt_cut_of_not_mem_prefix
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (r j : Fin (n + 1))
    (hr : 0 < x r)
    (hj : j ∉ prefixSet n pi r) :
    affineSubdivMap n pi x j < affineSubdivMap n pi x (pi r) := by sorry

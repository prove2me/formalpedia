-- Prove2me | Theorems.hex_b8.hex_34.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackLastVertexCore_retractedWeight_upper_apply_of_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore.retractedWeight_upper_apply_of_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:04.807149+00:00
-- url     : https://prove2.me/theorems/b8348156-b032-5d22-aeb5-f81ce6e77833
-- title:
--   Endpoint Stack Last Vertex Core: retracted Weight upper apply of zero
-- statement:
--   On an upper boundary facet, the retracted weights are the pushforward by the ordinary
--   last-vertex map of that barycentric simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackLastVertexCore.lean#L202-L210
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackLastVertexCore.lean#L202-L210

import Definitions.hex_7e.hex_95.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepCells
import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
import Definitions.hex_eb.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackLastVertexCore
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
variable {p d : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore.retractedWeight_upper_apply_of_zero
    (d : Nat) (pi : Equiv.Perm (Fin (d + 1)))
    (w : Delta (d + 1)) (hzero : w 0 = 0) (j : Fin (d + 1)) :
    retractedWeight d (RelativeSubdivisionCylinderCombinatorics.upperCell d pi) w j =
      ∑ i : Fin (d + 1), if upperLastIndex d pi i = j then w i.succ else 0 := by sorry

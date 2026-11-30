-- Prove2me | Theorems.hex_6f.hex_c1.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackLastVertexCore_lastSupportIndex_ne_of_coordinate_eq_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore.lastSupportIndex_ne_of_coordinate_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:42.383499+00:00
-- url     : https://prove2.me/theorems/6fc17992-186c-5144-a144-762e99022be5
-- title:
--   Endpoint Stack Last Vertex Core: last Support Index ne of coordinate eq zero
-- statement:
--   If one coordinate vanishes, the last-support selector cannot choose that coordinate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackLastVertexCore.lean#L95-L102
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackLastVertexCore.lean#L95-L102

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore.lastSupportIndex_ne_of_coordinate_eq_zero
    (x : Delta d) (k : Fin (d + 1)) (hk : x k = 0) :
    lastSupportIndex x ≠ k := by sorry

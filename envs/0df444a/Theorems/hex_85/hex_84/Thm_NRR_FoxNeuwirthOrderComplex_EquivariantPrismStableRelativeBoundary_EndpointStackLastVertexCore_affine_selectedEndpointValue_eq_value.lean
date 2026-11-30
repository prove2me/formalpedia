-- Prove2me | Theorems.hex_85.hex_84.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackLastVertexCore_affine_selectedEndpointValue_eq_value
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore.affine_selectedEndpointValue_eq_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:42.629422+00:00
-- url     : https://prove2.me/theorems/85842c51-ee33-5571-a1a0-49806aa25b8e
-- title:
--   Endpoint Stack Last Vertex Core: affine selected Endpoint Value eq value
-- statement:
--   The local affine interpolation of selected endpoint values is exactly an endpoint PL value at
--   an explicit retracted barycentric point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackLastVertexCore.lean#L231-L269
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackLastVertexCore.lean#L231-L269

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackLastVertexCore.affine_selectedEndpointValue_eq_value
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (N : Nat) (hN : N = A.level)
    (q : TopCell hp N) (r : RelativeSubdivisionCylinderCombinatorics.Cell (p - 1))
    (w : Delta p) :
    (fun c => ∑ i : Fin (p + 1), w i *
        A.map (RefinedAffineMap.vertex hp N q
          (endpointIndex (p := p) hp r i)) c) =
      RefinedAffineMap.value hp N A.map q
        (StandardSimplex.ofDelta (endpointRetractedWeight (p := p) hp r w)) := by sorry

-- Prove2me | Theorems.hex_7a.hex_47.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepEndpoints_upperOccurrenceBase_facetSignature
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.upperOccurrenceBase_facetSignature
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:16:58.913646+00:00
-- url     : https://prove2.me/theorems/7a476392-5645-5cb4-ba1c-9ca1ad414905
-- title:
--   Relative Subdivision One Step Endpoints: upper Occurrence Base facet Signature
-- statement:
--   Vertex signature of the refined upper endpoint before reindexing by level-`N + 1` top cells.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L228-L247
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L228-L247

import Definitions.hex_7e.hex_95.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepCells
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
import Definitions.hex_9f.hex_c9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepEndpoints
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open EndpointFaceRefinement
open RefinedAffineMap
open EquivariantPrismVertexParameters
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.upperOccurrenceBase_facetSignature
    (hp : Nat.Prime p) (N : Nat)
    (q : TopCell hp N) (pi : Equiv.Perm (Fin p)) (i : Fin p) :
    (RelativeSubdivisionOneStepCells.cellSystem hp N).facetSignature (upperOccurrenceBase hp N q pi) i =
      upperCylinderPoint
        (RefinedAffineMap.vertex hp (N + 1) (q.1, Fin.snoc q.2 pi)
          (Fin.cast (Nat.sub_add_cancel hp.pos).symm i)) := by sorry

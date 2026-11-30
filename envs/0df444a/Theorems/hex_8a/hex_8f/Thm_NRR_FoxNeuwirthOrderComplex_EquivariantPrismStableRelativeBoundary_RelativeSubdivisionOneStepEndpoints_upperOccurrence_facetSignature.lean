-- Prove2me | Theorems.hex_8a.hex_8f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepEndpoints_upperOccurrence_facetSignature
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.upperOccurrence_facetSignature
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:00.283873+00:00
-- url     : https://prove2.me/theorems/8a8fd000-6776-52f6-b4aa-f313a870389d
-- title:
--   Relative Subdivision One Step Endpoints: upper Occurrence facet Signature
-- statement:
--   Vertex signature of the canonical upper endpoint indexed by a level-`N + 1` top cell.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L250-L260
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L250-L260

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.upperOccurrence_facetSignature
    (hp : Nat.Prime p) (N : Nat) (q : TopCell hp (N + 1)) (i : Fin p) :
    (RelativeSubdivisionOneStepCells.cellSystem hp N).facetSignature (upperOccurrence hp N q) i =
      upperCylinderPoint (RefinedAffineMap.vertex hp (N + 1) q
        (Fin.cast (Nat.sub_add_cancel hp.pos).symm i)) := by sorry

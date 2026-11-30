-- Prove2me | Theorems.hex_ce.hex_89.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepEndpoints_lowerOccurrence_exhaustive
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.lowerOccurrence_exhaustive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:01.482747+00:00
-- url     : https://prove2.me/theorems/ce89d0ee-570f-50e5-bdd0-982931fff287
-- title:
--   Relative Subdivision One Step Endpoints: lower Occurrence exhaustive
-- statement:
--   Every lower-horizontal occurrence is the canonical lower occurrence of its level-`N` spatial
--   cell.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L264-L286
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L264-L286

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.lowerOccurrence_exhaustive
    (hp : Nat.Prime p) (N : Nat)
    (o : (RelativeSubdivisionOneStepCells.cellSystem hp N).FacetOccurrence)
    (ho : (RelativeSubdivisionOneStepCells.cellSystem hp N).IsLowerFacetOccurrence o) :
    ∃ q : TopCell hp N,
      (RelativeSubdivisionOneStepCells.cellSystem hp N).facetClass o = lowerFacet hp N q := by sorry

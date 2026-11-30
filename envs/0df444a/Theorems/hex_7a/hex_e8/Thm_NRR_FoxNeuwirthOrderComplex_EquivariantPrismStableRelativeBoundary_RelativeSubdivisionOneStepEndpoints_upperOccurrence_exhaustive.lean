-- Prove2me | Theorems.hex_7a.hex_e8.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepEndpoints_upperOccurrence_exhaustive
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.upperOccurrence_exhaustive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:02.355984+00:00
-- url     : https://prove2.me/theorems/7ae88807-9823-5674-9976-edf307ebff5d
-- title:
--   Relative Subdivision One Step Endpoints: upper Occurrence exhaustive
-- statement:
--   Every upper-horizontal occurrence is the canonical upper occurrence of a unique final
--   subdivision permutation over its level-`N` spatial prefix.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L290-L318
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L290-L318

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.upperOccurrence_exhaustive
    (hp : Nat.Prime p) (N : Nat)
    (o : (RelativeSubdivisionOneStepCells.cellSystem hp N).FacetOccurrence)
    (ho : (RelativeSubdivisionOneStepCells.cellSystem hp N).IsUpperFacetOccurrence o) :
    ∃ q : TopCell hp (N + 1),
      (RelativeSubdivisionOneStepCells.cellSystem hp N).facetClass o = upperFacet hp N q := by sorry

-- Prove2me | Theorems.hex_77.hex_b3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepEndpoints_lowerFacetOccurrenceVertex_eq
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.lowerFacetOccurrenceVertex_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:15:53.760688+00:00
-- url     : https://prove2.me/theorems/77b3ea17-4fc0-5461-8f89-3bc1fbc0622b
-- title:
--   Relative Subdivision One Step Endpoints: lower Facet Occurrence Vertex eq
-- statement:
--   Any representative of a canonical lower quotient facet has the prescribed endpoint geometry,
--   up to one simultaneous prime relabelling.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L345-L362
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L345-L362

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.lowerFacetOccurrenceVertex_eq
    (hp : Nat.Prime p) (N : Nat) (q : TopCell hp N)
    (o : (RelativeSubdivisionOneStepCells.cellSystem hp N).FacetOccurrence)
    (ho : (RelativeSubdivisionOneStepCells.cellSystem hp N).facetClass o = lowerFacet hp N q) :
    ∃ g : PrimeSymmetry hp, ∀ i,
      (RelativeSubdivisionOneStepCells.cellSystem hp N).facetSignature o i =
        g • lowerCylinderPoint (RefinedAffineMap.vertex hp N q
          (Fin.cast (Nat.sub_add_cancel hp.pos).symm i)) := by sorry

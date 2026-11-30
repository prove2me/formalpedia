-- Prove2me | Theorems.hex_80.hex_6d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeCollarMiddlePrismEndpointsCore_upperOccurrenceFacetMap_eq
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpointsCore.upperOccurrenceFacetMap_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:00.488152+00:00
-- url     : https://prove2.me/theorems/806dbf25-802c-553c-9790-15d915c284bf
-- title:
--   Relative Collar Middle Prism Endpoints Core: upper Occurrence Facet Map eq
-- statement:
--   The actual upper occurrence map is the refined spatial endpoint map at time one.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarMiddlePrismEndpointsCore.lean#L238-L244
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarMiddlePrismEndpointsCore.lean#L238-L244

import Definitions.hex_26.hex_36.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrism
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
import Definitions.hex_07.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpointsCore
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open SphereOddDegree
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpointsCore
open EndpointFaceRefinement
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismVertexParameters
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismHorizontalEndpointIdentification
open ExplicitAffineRelativeCollar
open RelativeCollarMiddlePrism
open RefinedAffineMap
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeCollarMiddlePrismEndpointsCore.upperOccurrenceFacetMap_eq
    (hp : Nat.Prime p) (N L : Nat)
    (q : TopCell hp N) (eta : RefinementWord p L) :
    EquivariantPrismNonhorizontalCancellation.occurrenceFacetMap hp N L
        (upperOccurrence hp N L q eta) =
      upperEndpointMap (endpointSpatialMap hp N L q eta) := by sorry

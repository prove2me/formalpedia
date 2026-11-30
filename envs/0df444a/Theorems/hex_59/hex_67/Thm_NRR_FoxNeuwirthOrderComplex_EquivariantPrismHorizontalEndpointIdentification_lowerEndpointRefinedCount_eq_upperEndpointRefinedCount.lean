-- Prove2me | Theorems.hex_59.hex_67.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_lowerEndpointRefinedCount_eq_upperEndpointRefinedCount
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.lowerEndpointRefinedCount_eq_upperEndpointRefinedCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:23.781924+00:00
-- url     : https://prove2.me/theorems/59671f0f-dbee-541d-8137-9910799ec111
-- title:
--   Equivariant Prism Horizontal Endpoint Identification: lower Endpoint Refined Count eq upper Endpoint Refined Count
-- statement:
--   Horizontal balance identifies the two refined endpoint counts represented by any compatible
--   assignment.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L726-L741
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L726-L741

import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_b1.hex_78.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismHorizontalEndpointIdentification
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
open AffinePositiveRayBoundary
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open EquivariantPrismNonhorizontalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.lowerEndpointRefinedCount_eq_upperEndpointRefinedCount
    (hp : Nat.Prime p) (N L : Nat) (a : Assignment hp N L)
    (hgp : ∀ q : PrismCell hp N L,
      AffinePositiveRayBoundary.VertexMap.GeneralPosition hp
        (localVertexMap hp N L a q)) :
    lowerEndpointRefinedCount hp N L a =
      upperEndpointRefinedCount hp N L a := by sorry

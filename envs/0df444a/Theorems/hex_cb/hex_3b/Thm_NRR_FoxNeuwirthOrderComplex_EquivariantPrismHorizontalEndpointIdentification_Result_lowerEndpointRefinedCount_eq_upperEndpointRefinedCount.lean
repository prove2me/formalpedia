-- Prove2me | Theorems.hex_cb.hex_3b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_Result_lowerEndpointRefinedCount_eq_upperEndpointRefinedCount
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.Result.lowerEndpointRefinedCount_eq_upperEndpointRefinedCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:51:35.772161+00:00
-- url     : https://prove2.me/theorems/cb3b6f91-f79f-5fd0-9091-2e36365f3783
-- title:
--   Result: lower Endpoint Refined Count eq upper Endpoint Refined Count
-- statement:
--   Endpoint-count equality specialized to the compatible generic perturbation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L744-L752
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L744-L752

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.Result.lowerEndpointRefinedCount_eq_upperEndpointRefinedCount
    (hp : Nat.Prime p) (N L : Nat)
    {F0 F1 : EquivariantCoordinateHomotopy.ZeroFreeMap hp}
    (H : EquivariantCoordinateHomotopy.ZeroFreeHomotopy hp F0 F1)
    (m : Real) (R : Result hp N L H m) :
    lowerEndpointRefinedCount hp N L R.assignment =
      upperEndpointRefinedCount hp N L R.assignment := by sorry

-- Prove2me | Theorems.hex_7e.hex_51.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepBoundaryBase_endpointBasePairing_eq_upper_sub_lower
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundaryBase.endpointBasePairing_eq_upper_sub_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:31.498239+00:00
-- url     : https://prove2.me/theorems/7e51e320-3719-5285-a633-9995cfe592a7
-- title:
--   Relative Subdivision One Step Boundary Base: endpoint Base Pairing eq upper sub lower
-- statement:
--   The endpoint part of the base chain is the refined upper chain minus the coarse lower chain.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundaryBase.lean#L127-L231
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundaryBase.lean#L127-L231

import Definitions.hex_9f.hex_c9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepEndpoints
import Definitions.hex_f2.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundaryBase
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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundaryBase
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundaryBase.endpointBasePairing_eq_upper_sub_lower
    (hp : Nat.Prime p) (N : Nat)
    (W : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet → ZMod p) :
    endpointBasePairing hp N W =
      upperEndpointPairing hp N W - lowerEndpointPairing hp N W := by sorry

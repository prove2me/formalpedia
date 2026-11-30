-- Prove2me | Theorems.hex_be.hex_1f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepBoundary_facetOrbitIndicator_smul
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary.facetOrbitIndicator_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:42.815852+00:00
-- url     : https://prove2.me/theorems/be1fde1c-80cf-5f98-9f33-6c4ed050e962
-- title:
--   Relative Subdivision One Step Boundary: facet Orbit Indicator smul
-- statement:
--   Simultaneous prime translation does not change the quotient-facet characteristic weight.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundary.lean#L77-L106
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundary.lean#L77-L106

import Definitions.hex_f2.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundaryBase
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_c7.hex_ae.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundary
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
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open EquivariantPrismVertexParameters
open RefinedAffineMap
open EquivariantPrismNonhorizontalCancellation
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary.facetOrbitIndicator_smul
    (hp : Nat.Prime p) (N : Nat)
    (s : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet)
    (g : PrimeSymmetry hp) (v : Fin p → CylinderPoint p) :
    facetOrbitIndicator hp N s (fun i => g • v i) =
      facetOrbitIndicator hp N s v := by sorry

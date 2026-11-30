-- Prove2me | Theorems.hex_8c.hex_de.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepBoundary_sideMapWeight_smul
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary.sideMapWeight_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:16:37.784418+00:00
-- url     : https://prove2.me/theorems/8cdee317-1c4b-5575-95f8-f4a5f0ce0312
-- title:
--   Relative Subdivision One Step Boundary: side Map Weight smul
-- statement:
--   The side-map weight is invariant under prime relabelling.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundary.lean#L347-L359
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundary.lean#L347-L359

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary.sideMapWeight_smul
    (hp : Nat.Prime p) (N : Nat)
    (s : (RelativeSubdivisionOneStepCells.cellSystem hp N).Facet) (r : RelativeSubdivisionCylinderCombinatorics.Cell (p - 2))
    (g : PrimeSymmetry hp) (tau : Delta (p - 2) → Realization p) :
    sideMapWeight hp N s r (fun x => g • tau x) =
      sideMapWeight hp N s r tau := by sorry

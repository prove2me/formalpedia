-- Prove2me | Theorems.hex_71.hex_3b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackIteratedAffinePullback_reverse_build_upperFixed
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackIteratedAffinePullback.reverse_build_upperFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:56:50.027215+00:00
-- url     : https://prove2.me/theorems/713b41f6-2b03-56d3-b0f1-d6156aef7e2c
-- title:
--   Endpoint Stack Iterated Affine Pullback: reverse build upper Fixed
-- statement:
--   Reversing a built stack gives exact values at its upper horizontal boundary.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackIteratedAffinePullback.lean#L251-L279
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackIteratedAffinePullback.lean#L251-L279

import Definitions.hex_6e.hex_8b.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChartMapCollarRepresentation
import Definitions.hex_03.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionEndpointCollar
import Definitions.hex_e8.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackIteratedAffinePullback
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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackIteratedAffinePullback
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open CompatibleRefinedChartHomotopy
open CompatibleChartMapOneStep
open ChartMapCollarRepresentation
open RelativeSubdivisionEndpointCollar
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open ExplicitAffineRelativeCollar.Polynomials
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackIteratedAffinePullback.reverse_build_upperFixed
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F) (k : Nat) :
    ∀ s : (ExplicitAffineRelativeCollarReverse.reverseCells
      (positiveWitness hp A.level k).collar.cells).VertexSlot,
      ((ExplicitAffineRelativeCollarReverse.reverseCells
        (positiveWitness hp A.level k).collar.cells).slotPoint s).time.1 = 1 →
        vectorValue hp
            (ExplicitAffineRelativeCollarReverse.reverseCells
              (positiveWitness hp A.level k).collar.cells)
            (reverseAssignment (positiveWitness hp A.level k).collar.cells
              (build hp A k).assignment)
            (sampleVertex hp
              (ExplicitAffineRelativeCollarReverse.reverseCells
                (positiveWitness hp A.level k).collar.cells) s) =
          A.map
            ((ExplicitAffineRelativeCollarReverse.reverseCells
              (positiveWitness hp A.level k).collar.cells).slotPoint s).spatial := by sorry

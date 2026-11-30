-- Prove2me | Theorems.hex_d7.hex_af.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_CompatibleRefinedChartHomotopyPrism_upper_boundary_value
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism.upper_boundary_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:51:11.760751+00:00
-- url     : https://prove2.me/theorems/d7afd7e6-838d-5640-8136-8dbbae92d987
-- title:
--   Compatible Refined Chart Homotopy Prism: upper boundary value
-- statement:
--   Exact upper boundary value of the middle assignment.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CompatibleRefinedChartHomotopyPrism.lean#L436-L468
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CompatibleRefinedChartHomotopyPrism.lean#L436-L468

import Definitions.hex_92.hex_b0.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleChartMapOneStep
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_b1.hex_07.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopyPrism
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarAssignmentCompose
open AffinePositiveRayBoundary
open CompatibleRefinedChartHomotopy
open SubdivisionPrismCharts
open EquivariantPrismSubdivisionMargin
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism.upper_boundary_value
    (hp : Nat.Prime p) {N : Nat} {K0 K1 : ChartMap hp N}
    (J : ChartHomotopy hp N K0 K1) (L : Nat)
    (s : (RelativeCollarMiddlePrism.cellSystem hp N L).VertexSlot)
    (hs : ((RelativeCollarMiddlePrism.cellSystem hp N L).slotPoint s).time.1 = 1) :
    vectorValue hp (RelativeCollarMiddlePrism.cellSystem hp N L) (assignment hp J L)
        (sampleVertex hp (RelativeCollarMiddlePrism.cellSystem hp N L) s) =
      K1.value s.1.1.1
        (staircasePoint hp s.1.1.2
          (StandardSimplex.ofDelta
            (affineCompMap p L s.1.2
              (stdSimplex.vertex (S := Real) s.2)))).1 := by sorry

-- Prove2me | Theorems.hex_d0.hex_16.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ChartMapCollarRepresentation_upper_boundary_represents_base
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation.upper_boundary_represents_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:53:34.169656+00:00
-- url     : https://prove2.me/theorems/d0163bac-dcfc-5201-aefd-8984500197d6
-- title:
--   Chart Map Collar Representation: upper boundary represents base
-- statement:
--   When the upper endpoint is a refinement of a base chart map, the complete upper prism
--   boundary represents that base map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChartMapCollarRepresentation.lean#L320-L350
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChartMapCollarRepresentation.lean#L320-L350

import Definitions.hex_b1.hex_07.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopyPrism
import Definitions.hex_b6.hex_13.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentReverse
import Definitions.hex_6e.hex_8b.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChartMapCollarRepresentation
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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open CompatibleRefinedChartHomotopy
variable {p N A B M L : Nat}
variable {hp : Nat.Prime p}
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open SubdivisionPrismCharts
open CompatibleRefinedChartHomotopyPrism

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ChartMapCollarRepresentation.upper_boundary_represents_base
    (hp : Nat.Prime p) {N0 d : Nat}
    (K : ChartMap hp N0) {K0 : ChartMap hp (N0 + d)}
    (J : ChartHomotopy hp (N0 + d) K0 (K.refine d))
    (L : Nat) :
    RepresentsAtTime
      (RelativeCollarMiddlePrism.cellSystem hp (N0 + d) L) K
      (vectorValue hp (RelativeCollarMiddlePrism.cellSystem hp (N0 + d) L)
        (CompatibleRefinedChartHomotopyPrism.assignment hp J L)) 1 := by sorry

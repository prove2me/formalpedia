-- Prove2me | Theorems.hex_d7.hex_ef.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_CompatibleChartMapOneStep_vectorValue_assignment_sample
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep.vectorValue_assignment_sample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:48:18.712165+00:00
-- url     : https://prove2.me/theorems/d7ef6e14-b72b-5566-a47b-24e1e18441c9
-- title:
--   Compatible Chart Map One Step: vector Value assignment sample
-- statement:
--   The Compatible Chart Map One Step construction uses the vector Value assignment sample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CompatibleChartMapOneStep.lean#L195-L201
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CompatibleChartMapOneStep.lean#L195-L201

import Definitions.hex_59.hex_42.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopy
import Definitions.hex_01.hex_b4.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentCompose
import Definitions.hex_92.hex_b0.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleChartMapOneStep
import Theorems.hex_1e.hex_c6.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackAffinePullbackDescent_vectorValue_assignment_sample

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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open AffinePositiveRayBoundary
open CompatibleRefinedChartHomotopy
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary.VertexMap
open EndpointFaceRefinement
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep.vectorValue_assignment_sample
    (hp : Nat.Prime p) {N : Nat} (K : ChartMap hp N)
    (s : (Cells hp N).VertexSlot) :
    vectorValue hp (Cells hp N) (assignment hp K)
        (sampleVertex hp (Cells hp N) s) =
      localVector hp K s := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep.vectorValue_assignment_sample

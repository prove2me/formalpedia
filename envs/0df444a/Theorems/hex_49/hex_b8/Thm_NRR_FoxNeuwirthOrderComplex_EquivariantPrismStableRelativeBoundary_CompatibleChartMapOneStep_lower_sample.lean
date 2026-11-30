-- Prove2me | Theorems.hex_49.hex_b8.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_CompatibleChartMapOneStep_lower_sample
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep.lower_sample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:48:18.897811+00:00
-- url     : https://prove2.me/theorems/49b85caf-b3f1-543e-b9b7-b5b83f413161
-- title:
--   Compatible Chart Map One Step: lower sample
-- statement:
--   Lower-boundary samples are the current chart-map values at native vertices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CompatibleChartMapOneStep.lean#L257-L273
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CompatibleChartMapOneStep.lean#L257-L273

import Definitions.hex_59.hex_42.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopy
import Definitions.hex_01.hex_b4.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentCompose
import Definitions.hex_92.hex_b0.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleChartMapOneStep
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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleChartMapOneStep.lower_sample
    (hp : Nat.Prime p) {N : Nat} (K : ChartMap hp N)
    (q : TopCell hp N) (i : Fin p) :
    vectorValue hp (Cells hp N) (assignment hp K)
        (sampleVertex hp (Cells hp N)
          ((q, RelativeSubdivisionCylinderCombinatorics.lowerCell (p - 1)), i.succ)) =
      K.value q (StandardSimplex.ofDelta (stdSimplex.vertex (S := Real)
        (Fin.cast (Nat.sub_add_cancel hp.pos).symm i))) := by sorry

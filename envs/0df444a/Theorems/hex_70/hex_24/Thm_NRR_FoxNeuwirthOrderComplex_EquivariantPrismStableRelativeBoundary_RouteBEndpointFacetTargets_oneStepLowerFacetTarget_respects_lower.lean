-- Prove2me | Theorems.hex_70.hex_24.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBEndpointFacetTargets_oneStepLowerFacetTarget_respects_lower
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBEndpointFacetTargets.oneStepLowerFacetTarget_respects_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:59:28.683531+00:00
-- url     : https://prove2.me/theorems/7024efee-8773-504f-820a-f2ea31ddf7ab
-- title:
--   Route BEndpoint Facet Targets: one Step Lower Facet Target respects lower
-- statement:
--   The target leaves every lower-horizontal local scalar coordinate fixed.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBEndpointFacetTargets.lean#L282-L323
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBEndpointFacetTargets.lean#L282-L323

import Definitions.hex_81.hex_1e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetWitnessRealization
import Definitions.hex_e8.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackIteratedAffinePullback
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_f3.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBEndpointFacetTargets
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBEndpointFacetTargets
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open CompatibleRefinedChartHomotopy
open CompatibleChartMapOneStep
open EndpointStackIteratedAffinePullback
variable {p : Nat}
set_option maxRecDepth 8000

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBEndpointFacetTargets.oneStepLowerFacetTarget_respects_lower
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : StableRegularApproximation hp F)
    (q : (RelativeSubdivisionOneStepCells.cellSystem hp A.toRegularApproximation.level).Cell)
    (k : Fin (p + 1)) :
    ∀ (i : Fin (p + 1)) (j : Fin p),
      ((RelativeSubdivisionOneStepCells.cellSystem hp A.toRegularApproximation.level).vertex q i).time.1 = 0 →
      oneStepLowerFacetTarget hp A q k i j =
        (localVertexMap hp (RelativeSubdivisionOneStepCells.cellSystem hp A.toRegularApproximation.level)
          (CompatibleChartMapOneStep.assignment hp
            (baseOriginalPLMap hp A.toRegularApproximation)) q).value i j := by sorry

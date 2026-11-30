-- Prove2me | Theorems.hex_bf.hex_d7.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBEndpointFacetTargets_facetMatrix_oneStepLowerFacetTarget
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBEndpointFacetTargets.facetMatrix_oneStepLowerFacetTarget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:59:04.870986+00:00
-- url     : https://prove2.me/theorems/bfd7cc06-d2a3-5558-8213-b7ab1802edca
-- title:
--   Route BEndpoint Facet Targets: facet Matrix one Step Lower Facet Target
-- statement:
--   The selected target facet matrix is a column permutation of the endpoint regularity matrix.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBEndpointFacetTargets.lean#L240-L256
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBEndpointFacetTargets.lean#L240-L256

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBEndpointFacetTargets.facetMatrix_oneStepLowerFacetTarget
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : StableRegularApproximation hp F)
    (q : (RelativeSubdivisionOneStepCells.cellSystem hp A.toRegularApproximation.level).Cell)
    (k : Fin (p + 1)) :
    facetMatrix hp (⟨oneStepLowerFacetTarget hp A q k⟩ : VertexMap p) k =
      (augmentedMatrix hp A.toRegularApproximation.level
        A.toRegularApproximation.map q.1).submatrix (augmentedRowEquiv hp)
          (fun i => augmentedRowEquiv hp (lowerFacetPermutation hp q k i)) := by sorry

-- Prove2me | Theorems.hex_5f.hex_6a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_exists_common_endpoint_oscillation
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.exists_common_endpoint_oscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:24:44.345145+00:00
-- url     : https://prove2.me/theorems/5f6af1e5-d532-5800-b5fc-d055e07c89ad
-- title:
--   Equivariant Prism Stable Relative Boundary: exists common endpoint oscillation
-- statement:
--   One spatial level can be chosen so that both endpoint maps have small oscillation on every
--   refined top simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismStableRelativeBoundary.lean#L754-L769
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismStableRelativeBoundary.lean#L754-L769

import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Definitions.hex_07.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpointsCore
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericPerturbation
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGlobalCancellation
open EquivariantPrismSubdivisionMargin
open EquivariantPrismHorizontalEndpointIdentification
open EndpointFaceRefinement
open RelativeCollarMiddlePrismEndpointsCore
open RefinedAffineMap
open SubdivisionPrismCharts
variable {p : Nat}
set_option maxHeartbeats 0

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.exists_common_endpoint_oscillation
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp) {eps : Real} (heps : 0 < eps) :
    ∃ N : Nat,
      (∀ (q : TopCell hp N) (u v : StandardSimplex (p - 1)),
        dist (F₀.map (chart hp N q (StandardSimplex.toDelta u)))
          (F₀.map (chart hp N q (StandardSimplex.toDelta v))) < eps) ∧
      (∀ (q : TopCell hp N) (u v : StandardSimplex (p - 1)),
        dist (F₁.map (chart hp N q (StandardSimplex.toDelta u)))
          (F₁.map (chart hp N q (StandardSimplex.toDelta v))) < eps) := by sorry

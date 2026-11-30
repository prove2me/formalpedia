-- Prove2me | Theorems.hex_48.hex_f3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_collarExistence_implies_lower_deviationSkeletonFree
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.collarExistence_implies_lower_deviationSkeletonFree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:28:29.560478+00:00
-- url     : https://prove2.me/theorems/48f3a6e3-425b-5969-8733-60a204abf89f
-- title:
--   Equivariant Prism Stable Relative Boundary: collar Existence implies lower deviation Skeleton Free
-- statement:
--   The currently stated arbitrary collar-existence theorem would also force every lower
--   endpoint to satisfy the stronger sign-independent skeleton condition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarExistenceAudit.lean#L318-L330
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarExistenceAudit.lean#L318-L330

import Definitions.hex_fb.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarComparison
import Definitions.hex_7f.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarExistenceAudit
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismGenericPerturbation
open RefinedAffineMap
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EndpointFaceRefinement
open RelativeCollarMiddlePrismEndpointsCore
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.collarExistence_implies_lower_deviationSkeletonFree
    (HC : StableCollarExistenceTheorem) :
    ∀ {p : Nat} (hp : Nat.Prime p)
      (F₀ F₁ : ZeroFreeMap hp)
      (H : ZeroFreeHomotopy hp F₀ F₁)
      (A₀ : StableRegularApproximation hp F₀.map)
      (A₁ : StableRegularApproximation hp F₁.map),
      DeviationSkeletonFree hp A₀.toRegularApproximation.level
        A₀.toRegularApproximation.map := by sorry

-- Prove2me | Theorems.hex_a4.hex_70.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarConstructionAffinePullback_fineFullCollarConstruction_affinePullback
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarConstructionAffinePullback.fineFullCollarConstruction_affinePullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:02:14.677891+00:00
-- url     : https://prove2.me/theorems/a4706e91-0304-502d-b688-427ba7e028db
-- title:
--   Stable Full Collar Construction Affine Pullback: fine Full Collar Construction affine Pullback
-- statement:
--   Step 4: the full fine collar exists for every supplied stable endpoint pair and zero-free
--   homotopy.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarConstructionAffinePullback.lean#L772-L775
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarConstructionAffinePullback.lean#L772-L775

import Definitions.hex_e8.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackIteratedAffinePullback
import Definitions.hex_f5.hex_a4.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRelativeMesh
import Definitions.hex_f5.hex_57.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarComposeDescribed
import Definitions.hex_65.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarConstructionAffinePullback
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarConstructionAffinePullback
open RefinedAffineMap
open EquivariantCoordinateHomotopy
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open ExplicitAffineRelativeCollarComposeDescribed
open CompatibleRefinedChartHomotopy
open CompatibleRefinedChartHomotopyPrism
open ChartMapCollarRepresentation
open EndpointStackIteratedAffinePullback
open RelativeSubdivisionEndpointCollar
open RelativeCollarMiddlePrismEndpoints
open StableFullCollarOriginMargin
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarConstructionAffinePullback.fineFullCollarConstruction_affinePullback :
    FineFullCollarConstructionTheorem := by sorry

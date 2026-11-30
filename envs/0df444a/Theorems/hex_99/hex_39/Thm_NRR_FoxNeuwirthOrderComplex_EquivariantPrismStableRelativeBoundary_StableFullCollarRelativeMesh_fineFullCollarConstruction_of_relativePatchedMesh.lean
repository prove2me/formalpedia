-- Prove2me | Theorems.hex_99.hex_39.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRelativeMesh_fineFullCollarConstruction_of_relativePatchedMesh
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh.fineFullCollarConstruction_of_relativePatchedMesh
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:33.176984+00:00
-- url     : https://prove2.me/theorems/9939d592-047f-5003-806f-9202c4b3015f
-- title:
--   Stable Full Collar Relative Mesh: fine Full Collar Construction of relative Patched Mesh
-- statement:
--   The concrete relative-mesh theorem closes the original item-4 construction proposition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRelativeMesh.lean#L347-L351
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRelativeMesh.lean#L347-L351

import Definitions.hex_2a.hex_7a.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMargin
import Definitions.hex_f5.hex_a4.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRelativeMesh
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open AffinePositiveRayBoundary
open StablePatchedHomotopyBoundary
open StablePatchedHomotopyFineMargin
open StableFullCollarOriginMargin
open EquivariantPrismSubdivisionMargin
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh.fineFullCollarConstruction_of_relativePatchedMesh
    (HM : FineRelativePatchedMeshConstructionTheorem) :
    FineFullCollarConstructionTheorem := by sorry

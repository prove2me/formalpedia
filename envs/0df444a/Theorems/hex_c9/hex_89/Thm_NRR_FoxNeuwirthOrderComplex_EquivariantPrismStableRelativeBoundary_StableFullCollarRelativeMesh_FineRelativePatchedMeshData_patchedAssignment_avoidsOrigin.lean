-- Prove2me | Theorems.hex_c9.hex_89.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRelativeMesh_FineRelativePatchedMeshData_patchedAssignment_avoidsOrigin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh.FineRelativePatchedMeshData.patchedAssignment_avoidsOrigin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:32.840048+00:00
-- url     : https://prove2.me/theorems/c9892d2c-7f67-51ec-b0fd-9ac06cd3a583
-- title:
--   Fine Relative Patched Mesh Data: patched Assignment avoids Origin
-- statement:
--   The patched affine assignment on every certified relative-mesh cell avoids the origin.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRelativeMesh.lean#L291-L302
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRelativeMesh.lean#L291-L302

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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh.FineRelativePatchedMeshData

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRelativeMesh.FineRelativePatchedMeshData.patchedAssignment_avoidsOrigin
    {hp : Nat.Prime p}
    {F₀ F₁ : ZeroFreeMap hp}
    {H : ZeroFreeHomotopy hp F₀ F₁}
    {A₀ : StableRegularApproximation hp F₀.map}
    {A₁ : StableRegularApproximation hp F₁.map}
    (D : FineRelativePatchedMeshData hp H A₀ A₁)
    (q : D.collar.cells.Cell) :
    AvoidsOrigin
      (localVertexMap hp D.collar.cells
        (patchedBoundaryAssignment hp D.collar.cells F₀ F₁ H A₀ A₁) q) := by sorry

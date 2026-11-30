-- Prove2me | Theorems.hex_7a.hex_87.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StablePatchedHomotopyBoundary_horizontalVertexFixed_patchedBoundaryAssignment
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyBoundary.horizontalVertexFixed_patchedBoundaryAssignment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:34:22.313838+00:00
-- url     : https://prove2.me/theorems/7a87f7a4-e6d1-5af4-bc71-dbb749a1736e
-- title:
--   Stable Patched Homotopy Boundary: horizontal Vertex Fixed patched Boundary Assignment
-- statement:
--   Exact frozen-boundary matching for every horizontal vertex slot of an endpoint-identified
--   relative collar.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyBoundary.lean#L220-L237
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyBoundary.lean#L220-L237

import Definitions.hex_d3.hex_bc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableEndpointBridges
import Definitions.hex_e0.hex_fd.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyBoundary
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyBoundary
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open StableCollarRelativeSubdivisionExact
open StableEndpointBridges
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyBoundary.horizontalVertexFixed_patchedBoundaryAssignment
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    {M L : Nat}
    (C : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L) :
    HorizontalVertexFixed hp A₀ A₁ C
      (patchedBoundaryAssignment hp C.cells F₀ F₁ H A₀ A₁) := by sorry

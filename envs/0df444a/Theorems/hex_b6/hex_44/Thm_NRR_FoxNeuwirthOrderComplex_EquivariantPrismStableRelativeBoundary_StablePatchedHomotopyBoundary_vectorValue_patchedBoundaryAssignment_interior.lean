-- Prove2me | Theorems.hex_b6.hex_44.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StablePatchedHomotopyBoundary_vectorValue_patchedBoundaryAssignment_interior
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyBoundary.vectorValue_patchedBoundaryAssignment_interior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:35:34.249289+00:00
-- url     : https://prove2.me/theorems/b6440f07-90d2-5055-9e6c-b97b8ab46fc9
-- title:
--   Stable Patched Homotopy Boundary: vector Value patched Boundary Assignment interior
-- statement:
--   At every nonhorizontal sampled vertex, the patched assignment is the actual value of the
--   continuous patched homotopy.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyBoundary.lean#L200-L216
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StablePatchedHomotopyBoundary.lean#L200-L216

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StablePatchedHomotopyBoundary.vectorValue_patchedBoundaryAssignment_interior
    {N₀ N₁ M L : Nat}
    (hp : Nat.Prime p)
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    (x : GlobalVertex hp C)
    (hx₀ : (globalPoint hp C x).time.1 ≠ 0)
    (hx₁ : (globalPoint hp C x).time.1 ≠ 1) :
    vectorValue hp C (patchedBoundaryAssignment hp C F₀ F₁ H A₀ A₁) x =
      (stablePatchedHomotopy hp F₀ F₁ H A₀ A₁).map
        (EquivariantPrismVertexParameters.CylinderPoint.toProd (globalPoint hp C x)) := by sorry

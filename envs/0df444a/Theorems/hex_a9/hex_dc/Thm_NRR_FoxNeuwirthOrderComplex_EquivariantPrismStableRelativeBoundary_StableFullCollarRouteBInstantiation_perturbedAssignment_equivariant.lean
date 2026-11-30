-- Prove2me | Theorems.hex_a9.hex_dc.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBInstantiation_perturbedAssignment_equivariant
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBInstantiation.perturbedAssignment_equivariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:25:59.164856+00:00
-- url     : https://prove2.me/theorems/a9dc3ca2-73b2-5fd2-9061-25ffd54e477d
-- title:
--   Stable Full Collar Route BInstantiation: perturbed Assignment equivariant
-- statement:
--   The selected full assignment remains prime-equivariant.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBInstantiation.lean#L102-L115
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBInstantiation.lean#L102-L115

import Definitions.hex_78.hex_2b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBComplete
import Definitions.hex_90.hex_65.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBInstantiation
set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBInstantiation
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGenericPerturbation
open StableFullCollarOriginMargin
open StableFullCollarRouteB
open StableFullCollarRouteBComplete
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBInstantiation.perturbedAssignment_equivariant
    (hp : Nat.Prime p)
    (F0 F1 : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F0 F1)
    (A0 : StableRegularApproximation hp F0.map)
    (A1 : StableRegularApproximation hp F1.map)
    (eps : Real) (heps : 0 < eps)
    (g : PrimeSymmetry hp)
    (v : GlobalVertex hp (baseData hp F0 F1 H A0 A1).collar.cells) :
    vectorValue hp (baseData hp F0 F1 H A0 A1).collar.cells
        (perturbedAssignment hp F0 F1 H A0 A1 eps heps) (g • v) =
      g • vectorValue hp (baseData hp F0 F1 H A0 A1).collar.cells
        (perturbedAssignment hp F0 F1 H A0 A1 eps heps) v := by sorry

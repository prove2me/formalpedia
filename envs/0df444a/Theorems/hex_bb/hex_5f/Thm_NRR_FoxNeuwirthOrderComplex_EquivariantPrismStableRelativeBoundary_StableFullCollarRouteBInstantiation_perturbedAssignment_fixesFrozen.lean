-- Prove2me | Theorems.hex_bb.hex_5f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBInstantiation_perturbedAssignment_fixesFrozen
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBInstantiation.perturbedAssignment_fixesFrozen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:26:00.64481+00:00
-- url     : https://prove2.me/theorems/bb5fc7b3-0da5-53ac-9ace-666130f3465c
-- title:
--   Stable Full Collar Route BInstantiation: perturbed Assignment fixes Frozen
-- statement:
--   Every frozen parameter is preserved literally.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBInstantiation.lean#L87-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBInstantiation.lean#L87-L99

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBInstantiation.perturbedAssignment_fixesFrozen
    (hp : Nat.Prime p)
    (F0 F1 : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F0 F1)
    (A0 : StableRegularApproximation hp F0.map)
    (A1 : StableRegularApproximation hp F1.map)
    (eps : Real) (heps : 0 < eps)
    {s : Parameter hp (baseData hp F0 F1 H A0 A1).collar.cells}
    (hs : IsFrozenParameter hp
      (baseData hp F0 F1 H A0 A1).collar.cells s) :
    perturbedAssignment hp F0 F1 H A0 A1 eps heps s =
      (baseData hp F0 F1 H A0 A1).assignment s := by sorry

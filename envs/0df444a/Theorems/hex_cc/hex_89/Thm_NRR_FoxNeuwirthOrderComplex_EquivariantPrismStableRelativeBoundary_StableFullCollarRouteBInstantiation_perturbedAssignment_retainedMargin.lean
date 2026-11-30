-- Prove2me | Theorems.hex_cc.hex_89.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBInstantiation_perturbedAssignment_retainedMargin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBInstantiation.perturbedAssignment_retainedMargin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:25:56.719341+00:00
-- url     : https://prove2.me/theorems/cc89289d-240f-5e38-a653-ddf67fa04b0e
-- title:
--   Stable Full Collar Route BInstantiation: perturbed Assignment retained Margin
-- statement:
--   Half of the Step 2 origin margin is retained by the selected assignment.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBInstantiation.lean#L118-L129
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBInstantiation.lean#L118-L129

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBInstantiation.perturbedAssignment_retainedMargin
    (hp : Nat.Prime p)
    (F0 F1 : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F0 F1)
    (A0 : StableRegularApproximation hp F0.map)
    (A1 : StableRegularApproximation hp F1.map)
    (eps : Real) (heps : 0 < eps) :
    LocalAffineCoordinateNormMargin hp
      (baseData hp F0 F1 H A0 A1).collar.cells
      (perturbedAssignment hp F0 F1 H A0 A1 eps heps)
      ((baseData hp F0 F1 H A0 A1).margin / 2) := by sorry

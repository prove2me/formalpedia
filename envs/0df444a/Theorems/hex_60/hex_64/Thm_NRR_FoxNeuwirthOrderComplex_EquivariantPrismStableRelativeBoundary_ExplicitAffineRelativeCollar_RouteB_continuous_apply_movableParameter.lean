-- Prove2me | Theorems.hex_60.hex_64.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_continuous_apply_movableParameter
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.continuous_apply_movableParameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:32.173211+00:00
-- url     : https://prove2.me/theorems/60649d61-2fa9-50a4-a815-c2eeb99f1d0f
-- title:
--   Route B: continuous apply movable Parameter
-- statement:
--   Evaluation at one movable coordinate is continuous in the product topology.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMovableParameterSpace.lean#L107-L110
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMovableParameterSpace.lean#L107-L110

import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Definitions.hex_ec.hex_36.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMovableParameterSpace
set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open RelativeGenericity
open EquivariantPrismGenericPerturbation
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.continuous_apply_movableParameter
    (q : MovableParameter hp C) :
    Continuous (fun x : MovableParameterSpace hp C => x q) := by sorry

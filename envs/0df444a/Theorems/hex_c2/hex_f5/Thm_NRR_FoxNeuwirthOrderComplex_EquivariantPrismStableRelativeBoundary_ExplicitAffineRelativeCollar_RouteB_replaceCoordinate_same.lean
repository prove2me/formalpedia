-- Prove2me | Theorems.hex_c2.hex_f5.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_replaceCoordinate_same
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.replaceCoordinate_same
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:56.923379+00:00
-- url     : https://prove2.me/theorems/c2f5dbad-28f6-5984-9bcb-08902292ee3a
-- title:
--   Route B: replace Coordinate same
-- statement:
--   The Route B construction uses the replace Coordinate same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMovableParameterSpace.lean#L64-L67
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMovableParameterSpace.lean#L64-L67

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.replaceCoordinate_same
    (x : MovableParameterSpace hp C) (q : MovableParameter hp C) (r : Real) :
    replaceCoordinate hp C x q r q = r := by sorry

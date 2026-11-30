-- Prove2me | Theorems.hex_7d.hex_3a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_volume_prod_eq_zero_of_fiberwise_eq_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.volume_prod_eq_zero_of_fiberwise_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:56:47.140069+00:00
-- url     : https://prove2.me/theorems/7d3a0b2b-d14b-56ab-9b1c-5283931a6d68
-- title:
--   Route B: volume prod eq zero of fiberwise eq zero
-- statement:
--   A product set whose every vector fiber is null is null.  This is the exact
--   Fubini step needed by the vector-block argument.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBVectorFiberElimination.lean#L44-L58
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBVectorFiberElimination.lean#L44-L58

import Definitions.hex_4e.hex_1a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBBadSetNullity
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_ba.hex_64.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBVectorFiberElimination
set_option autoImplicit true
open NRR
open MeasureTheory
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open RelativeGenericity
open EquivariantPrismGenericPerturbation

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.volume_prod_eq_zero_of_fiberwise_eq_zero
    {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν]
    (s : Set (X × Y))
    (hs : MeasurableSet s)
    (hfiber : ∀ x, ν {y | (x, y) ∈ s} = 0) :
    (μ.prod ν) s = 0 := by sorry

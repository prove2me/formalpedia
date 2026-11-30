-- Prove2me | Theorems.hex_98.hex_ee.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_volume_mixedFaceScalarFiber_eq_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.volume_mixedFaceScalarFiber_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:56:19.708818+00:00
-- url     : https://prove2.me/theorems/98ee0912-d561-5e19-87ea-c847bc216965
-- title:
--   Route B: volume mixed Face Scalar Fiber eq zero
-- statement:
--   Under one nonzero total orbit coefficient, the fixed-barycentric bad fiber
--   has one-dimensional Lebesgue measure zero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBAffineFibers.lean#L201-L209
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBAffineFibers.lean#L201-L209

import Definitions.hex_1d.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceIncidence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_28.hex_b6.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBAffineFibers
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open FoxNeuwirthOrderComplex
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.volume_mixedFaceScalarFiber_eq_zero
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (κ : MixedFaceCase hp C) (w : StandardSimplex p)
    (r : Fin (p - 1))
    (hr : deviationOrbitCoefficient hp C κ w r ≠ 0) :
    MeasureTheory.volume (mixedFaceScalarFiber hp C base x κ w) = 0 := by sorry

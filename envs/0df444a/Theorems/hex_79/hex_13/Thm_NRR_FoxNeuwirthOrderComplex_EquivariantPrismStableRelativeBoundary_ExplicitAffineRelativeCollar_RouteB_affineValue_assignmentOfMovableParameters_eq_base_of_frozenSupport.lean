-- Prove2me | Theorems.hex_79.hex_13.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_affineValue_assignmentOfMovableParameters_eq_base_of_frozenSupport
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.affineValue_assignmentOfMovableParameters_eq_base_of_frozenSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:57:55.333376+00:00
-- url     : https://prove2.me/theorems/79131bf0-ae84-552f-8529-20cd7bb52702
-- title:
--   Route B: affine Value assignment Of Movable Parameters eq base of frozen Support
-- statement:
--   Replacing movable parameters leaves an affine value unchanged whenever all
--   positive-weight local vertices are frozen.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSmallGenericPerturbation.lean#L105-L123
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSmallGenericPerturbation.lean#L105-L123

import Definitions.hex_93.hex_e2.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFullBadSetNullity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_c9.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSmallGenericPerturbation
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open RelativeGenericity
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open EquivariantPrismGenericPerturbation
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.affineValue_assignmentOfMovableParameters_eq_base_of_frozenSupport
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (q : C.Cell) (w : StandardSimplex p)
    (hsupport : ∀ k : Fin (p + 1), 0 < w k →
      ∀ c : Fin p, IsFrozenParameter hp C (localParameter hp C q k c)) :
    affineValue
      (localVertexMap hp C (assignmentOfMovableParameters hp C base x) q) w =
      affineValue (localVertexMap hp C base q) w := by sorry

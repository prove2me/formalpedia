-- Prove2me | Theorems.hex_70.hex_58.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_assignment_replace_selected_apply
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.assignment_replace_selected_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:59.515163+00:00
-- url     : https://prove2.me/theorems/7058ff19-e279-5f00-92dd-e4d3acde9887
-- title:
--   Route B: assignment replace selected apply
-- statement:
--   Replacing the selected coordinate evaluates a local scalar site by `t`
--   exactly when that site belongs to the selected orbit.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBAffineFibers.lean#L97-L131
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBAffineFibers.lean#L97-L131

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.assignment_replace_selected_apply
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (κ : MixedFaceCase hp C) (t : Real)
    (i : Fin (p + 1)) (j : Fin p) :
    assignmentOfMovableParameters hp C base
        (replaceCoordinate hp C x (κ.selectedParameter hp C) t)
        (localParameter hp C κ.cell i j) =
      if localParameter hp C κ.cell i j = κ.selectedParameter hp C then t
      else assignmentOfMovableParameters hp C base
        (replaceCoordinate hp C x (κ.selectedParameter hp C) 0)
        (localParameter hp C κ.cell i j) := by sorry

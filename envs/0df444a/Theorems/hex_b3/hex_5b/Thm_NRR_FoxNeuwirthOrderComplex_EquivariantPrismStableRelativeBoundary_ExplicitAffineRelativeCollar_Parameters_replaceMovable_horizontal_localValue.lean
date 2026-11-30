-- Prove2me | Theorems.hex_b3.hex_5b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_Parameters_replaceMovable_horizontal_localValue
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.Parameters.replaceMovable_horizontal_localValue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:25:40.873362+00:00
-- url     : https://prove2.me/theorems/b35b3ad3-2dcc-5aa0-be75-fe3acf1eebb3
-- title:
--   Parameters: replace Movable horizontal local Value
-- statement:
--   Replacing movable parameters leaves a horizontal local vertex unchanged.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollar.lean#L696-L705
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollar.lean#L696-L705

import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
open Geometry
open FoxNeuwirthOrderComplex
open MvPolynomial
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open AffinePositiveRayBoundary
variable {p : Nat}
attribute [instance]
  RelativeAffineCellSystem.instCellFintype
  RelativeAffineCellSystem.instCellDecidableEq
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.Parameters
variable {N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.Parameters.replaceMovable_horizontal_localValue
    (base : Assignment hp C) (move : MovableParameter hp C → Real)
    (s : C.VertexSlot)
    (hs : IsHorizontalPoint (C.slotPoint s)) :
    vectorValue hp C (replaceMovable hp C base move) (sampleVertex hp C s) =
      vectorValue hp C base (sampleVertex hp C s) := by sorry

-- Prove2me | Theorems.hex_59.hex_f4.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_horizontalVertexFixed_replaceMovable_endpointAdjustedAssignment
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.horizontalVertexFixed_replaceMovable_endpointAdjustedAssignment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:52.472274+00:00
-- url     : https://prove2.me/theorems/59f45e1e-4029-5fe0-baef-81c61fb1144d
-- title:
--   Explicit Affine Relative Collar: horizontal Vertex Fixed replace Movable endpoint Adjusted Assignment
-- statement:
--   Every movable perturbation of the endpoint-adjusted base assignment fixes the two supplied
--   endpoint approximations exactly on the horizontal vertices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L620-L651
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L620-L651

import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
import Mathlib.LinearAlgebra.Matrix.Reindex
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGlobalCancellation
open Parameters
open Polynomials
variable {p : Nat}
variable {N₀ N₁ M L : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.horizontalVertexFixed_replaceMovable_endpointAdjustedAssignment
    {F₀ F₁ : EquivariantCoordinateHomotopy.ZeroFreeMap hp}
    (hp : Nat.Prime p)
    (H : EquivariantCoordinateHomotopy.ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀.map)
    (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁.map)
    {M L : Nat}
    (C : EndpointIdentifiedRelativeAffineCollar hp
      A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
    (move : MovableParameter hp C.cells → Real) :
    HorizontalVertexFixed hp A₀ A₁ C
      (replaceMovable hp C.cells
        (endpointAdjustedAssignment hp C.cells H
          A₀.toRegularApproximation A₁.toRegularApproximation)
        move) := by sorry

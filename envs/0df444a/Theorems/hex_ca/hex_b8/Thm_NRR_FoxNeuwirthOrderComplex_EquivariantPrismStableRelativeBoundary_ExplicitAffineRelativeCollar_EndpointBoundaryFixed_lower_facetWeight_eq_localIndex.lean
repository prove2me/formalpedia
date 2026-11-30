-- Prove2me | Theorems.hex_ca.hex_b8.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_EndpointBoundaryFixed_lower_facetWeight_eq_localIndex
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointBoundaryFixed.lower_facetWeight_eq_localIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:52:21.312604+00:00
-- url     : https://prove2.me/theorems/cab806fd-fcc8-5d26-b639-d5902a1cc992
-- title:
--   Endpoint Boundary Fixed: lower facet Weight eq local Index
-- statement:
--   Weight of a lower horizontal facet is the refined local index of its prescribed endpoint cell.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L667-L681
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L667-L681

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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointBoundaryFixed
variable {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
variable (hp : Nat.Prime p)
variable (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
variable (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
variable {M L : Nat}
variable (C : EndpointIdentifiedRelativeAffineCollar hp
  A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
variable (a : Assignment hp C.cells)
variable (B : EndpointBoundaryFixed hp A₀ A₁ C a)
include B

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointBoundaryFixed.lower_facetWeight_eq_localIndex
    (q : RefinedAffineMap.TopCell hp A₀.toRegularApproximation.level) :
    C.toFoxNeuwirthRelativeAffineCollar.facetWeight hp a (C.lowerFacet q) =
      RefinedAffineMap.localIndex hp A₀.toRegularApproximation.level
        A₀.toRegularApproximation.map q := by sorry

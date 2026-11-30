-- Prove2me | Theorems.hex_9f.hex_9a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_HorizontalVertexFixed_upperFacetVertexValuePrimeSmul
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.HorizontalVertexFixed.upperFacetVertexValuePrimeSmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:52:04.879164+00:00
-- url     : https://prove2.me/theorems/9f9a7fc9-a51d-5221-ba33-26e6547a6801
-- title:
--   Horizontal Vertex Fixed: upper Facet Vertex Value Prime Smul
-- statement:
--   Slotwise upper boundary fixing gives the ordered endpoint values up to the simultaneous prime
--   relabeling carried by the chosen quotient-facet representative.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L551-L582
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L551-L582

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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.HorizontalVertexFixed
variable {F₀ F₁ : RefinedAffineMap.ContinuousCoordinateMap p}
variable (hp : Nat.Prime p)
variable (A₀ : RefinedAffineMap.StableRegularApproximation hp F₀)
variable (A₁ : RefinedAffineMap.StableRegularApproximation hp F₁)
variable {M L : Nat}
variable (C : EndpointIdentifiedRelativeAffineCollar hp
  A₀.toRegularApproximation.level A₁.toRegularApproximation.level M L)
variable (a : Assignment hp C.cells)
variable (B : HorizontalVertexFixed hp A₀ A₁ C a)
include B

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.HorizontalVertexFixed.upperFacetVertexValuePrimeSmul
    (q : RefinedAffineMap.TopCell hp A₁.toRegularApproximation.level)
    (o : C.cells.FacetOccurrence)
    (ho : C.cells.facetClass o = C.upperFacet q) :
    ∃ g : PrimeSymmetry hp, ∀ i : Fin p,
      facetValue (localVertexMap hp C.cells a o.1) o.2 i =
        g • RefinedAffineMap.vertexValue hp A₁.toRegularApproximation.level
          A₁.toRegularApproximation.map q (refinedVertexIndex hp i) := by sorry

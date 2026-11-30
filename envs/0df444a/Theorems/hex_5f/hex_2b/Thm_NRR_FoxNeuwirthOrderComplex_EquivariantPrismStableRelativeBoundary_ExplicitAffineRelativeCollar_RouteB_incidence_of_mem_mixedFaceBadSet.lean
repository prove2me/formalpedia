-- Prove2me | Theorems.hex_5f.hex_2b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_incidence_of_mem_mixedFaceBadSet
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.incidence_of_mem_mixedFaceBadSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:57.955553+00:00
-- url     : https://prove2.me/theorems/5f2bf2ad-68b7-52fc-9e34-c1c3cc337e57
-- title:
--   Route B: incidence of mem mixed Face Bad Set
-- statement:
--   Membership in a case bad set reconstructs an explicit positive-ray
--   codimension-two incidence.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMixedFaceIncidence.lean#L135-L152
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMixedFaceIncidence.lean#L135-L152

import Definitions.hex_ec.hex_36.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMovableParameterSpace
import Definitions.hex_1d.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceIncidence
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.incidence_of_mem_mixedFaceBadSet
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (κ : MixedFaceCase hp C)
    (hx : x ∈ mixedFaceBadSet hp C base κ) :
    ∃ w : StandardSimplex p,
      w κ.omitted₀ = 0 ∧
      w κ.omitted₁ = 0 ∧
      (∀ r : Fin (p - 1),
        deviation hp
          (affineValue
            (Polynomials.localVertexMap hp C
              (assignmentOfMovableParameters hp C base x) κ.cell) w) r = 0) ∧
      0 < mean hp
        (affineValue
          (Polynomials.localVertexMap hp C
            (assignmentOfMovableParameters hp C base x) κ.cell) w) := by sorry

-- Prove2me | Theorems.hex_b2.hex_82.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_avoidsPositiveRayCodimTwo_of_avoids_all_mixedFaceBadSets
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.avoidsPositiveRayCodimTwo_of_avoids_all_mixedFaceBadSets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:58:16.955872+00:00
-- url     : https://prove2.me/theorems/b282f118-eeaa-57cb-9053-4ea9cc469e23
-- title:
--   Route B: avoids Positive Ray Codim Two of avoids all mixed Face Bad Sets
-- statement:
--   Avoidance of all mixed-face bad sets plus frozen-support safety gives the
--   direct codimension-two positive-ray condition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSmallGenericPerturbation.lean#L142-L171
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBSmallGenericPerturbation.lean#L142-L171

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.avoidsPositiveRayCodimTwo_of_avoids_all_mixedFaceBadSets
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (hfrozen : FrozenPositiveSupportRaySafe hp C
      (assignmentOfMovableParameters hp C base x))
    (havoid : ∀ κ : MixedFaceCase hp C,
      x ∉ mixedFaceBadSet hp C base κ)
    (q : C.Cell) :
    AvoidsPositiveRayCodimTwo hp
      (localVertexMap hp C
        (assignmentOfMovableParameters hp C base x) q) := by sorry

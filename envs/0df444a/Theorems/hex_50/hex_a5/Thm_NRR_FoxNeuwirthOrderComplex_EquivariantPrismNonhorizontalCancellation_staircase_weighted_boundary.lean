-- Prove2me | Theorems.hex_50.hex_a5.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_staircase_weighted_boundary
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.staircase_weighted_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:22.988015+00:00
-- url     : https://prove2.me/theorems/50a56a3d-3b7a-54d6-aa56-47f22a872ce1
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: staircase weighted boundary
-- statement:
--   Boundary formula for the staircase triangulation, after evaluation by an arbitrary weight.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1094-L1190
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1094-L1190

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.staircase_weighted_boundary
    {R X : Type} [CommRing R]
    (n : Nat) (sigma : Delta n -> X)
    (W : (Delta n -> X × Set.Icc (0 : Real) 1) -> R) :
    (∑ k : Fin (n + 1),
      ((-1 : R) ^ k.1) *
        ∑ j : Fin (n + 2),
          SimplicialChain.faceSign j *
            W (fun x => staircasePrismMap n sigma k (cofacePoint n j x))) =
      W (upperEndpointMap sigma) - W (lowerEndpointMap sigma) -
        ∑ r : Fin (n + 1),
          ((-1 : R) ^ r.1) *
            ∑ h : Fin n,
              ((-1 : R) ^ h.1) * W (sidePrismMap n sigma r h) := by sorry

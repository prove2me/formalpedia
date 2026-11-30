-- Prove2me | Theorems.hex_c4.hex_12.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_nonhorizontalContribution_eq_occurrence_sum
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.nonhorizontalContribution_eq_occurrence_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:32.304153+00:00
-- url     : https://prove2.me/theorems/c412fa6e-1e7d-5e5d-a84d-9e83457fa319
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: nonhorizontal Contribution eq occurrence sum
-- statement:
--   Occurrence expansion of the nonhorizontal signature contribution.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1433-L1517
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1433-L1517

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.nonhorizontalContribution_eq_occurrence_sum
    (hp : Nat.Prime p) (N L : Nat) (a : Assignment hp N L) :
    nonhorizontalContribution hp N L a =
      ∑ o : FacetOccurrence hp N L,
        occurrenceCoefficient hp N L o *
          nonhorizontalMapWeight hp N L a (occurrenceFacetMap hp N L o) := by sorry

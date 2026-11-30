-- Prove2me | Theorems.hex_8e.hex_66.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_genericStaircaseSpatialPoint_eq_map
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.genericStaircaseSpatialPoint_eq_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:02.632708+00:00
-- url     : https://prove2.me/theorems/8e66fc79-25c8-563b-9f65-f996574bec90
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: generic Staircase Spatial Point eq map
-- statement:
--   The explicit spatial barycentric formula is the standard-simplex pushforward.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L782-L791
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L782-L791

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.genericStaircaseSpatialPoint_eq_map
    (n : Nat) (k : Fin (n + 1)) (w : Delta (n + 1)) :
    genericStaircaseSpatialPoint n k w =
      stdSimplex.map (S := Real) (genericStaircaseSpatial k) w := by sorry

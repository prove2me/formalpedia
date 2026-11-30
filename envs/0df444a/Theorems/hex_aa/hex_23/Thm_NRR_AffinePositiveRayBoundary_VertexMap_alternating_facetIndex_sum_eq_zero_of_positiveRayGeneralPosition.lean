-- Prove2me | Theorems.hex_aa.hex_23.Thm_NRR_AffinePositiveRayBoundary_VertexMap_alternating_facetIndex_sum_eq_zero_of_positiveRayGeneralPosition
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.alternating_facetIndex_sum_eq_zero_of_positiveRayGeneralPosition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:15.725941+00:00
-- url     : https://prove2.me/theorems/aa23d04e-f643-5237-8c98-516ee481be6c
-- title:
--   Vertex Map: alternating facet Index sum eq zero of positive Ray General Position
-- statement:
--   Unconditional local affine Stokes under positive-ray-relative general position.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L2417-L2422
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L2417-L2422

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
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
open NRR.AffinePositiveRayBoundary
variable {p : Nat}
open NRR.AffinePositiveRayBoundary.VertexMap

theorem NRR.AffinePositiveRayBoundary.VertexMap.alternating_facetIndex_sum_eq_zero_of_positiveRayGeneralPosition
    (hp : Nat.Prime p) (V : VertexMap p)
    (hgp : PositiveRayGeneralPosition hp V) :
    ∑ k : Fin (p + 1), facetIndex hp V k = 0 := by sorry

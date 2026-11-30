-- Prove2me | Theorems.hex_be.hex_82.Thm_NRR_AffinePositiveRayBoundary_VertexMap_fullSimplexOfFacet_facetCoordinates
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.fullSimplexOfFacet_facetCoordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:23:31.496834+00:00
-- url     : https://prove2.me/theorems/be8249ab-6fc5-555d-a9e0-4f694ba0246c
-- title:
--   Vertex Map: full Simplex Of Facet facet Coordinates
-- statement:
--   Conversely, embedding the facet coordinates of a full simplex point with zero `k`-th
--   coordinate recovers that full simplex point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1619-L1627
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1619-L1627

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.fullSimplexOfFacet_facetCoordinates
    (hp : Nat.Prime p) (w : StandardSimplex p)
    (k : Fin (p + 1)) (hk : w k = 0) :
    fullSimplexOfFacet hp k (facetCoordinates hp w k hk) = w := by sorry

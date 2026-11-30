-- Prove2me | Theorems.hex_9c.hex_63.Thm_NRR_AffinePositiveRayBoundary_VertexMap_fullSimplexOfFacet_eq_zero_iff
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.fullSimplexOfFacet_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:23:30.150204+00:00
-- url     : https://prove2.me/theorems/9c63294f-629a-5462-b055-18caffdeae0d
-- title:
--   Vertex Map: full Simplex Of Facet eq zero iff
-- statement:
--   For an interior facet point, the inserted coordinate is the unique zero coordinate of its
--   full-simplex embedding.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1591-L1604
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1591-L1604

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.fullSimplexOfFacet_eq_zero_iff
    (hp : Nat.Prime p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1))
    (hu : StandardSimplex.IsInterior u)
    (j : Fin (p + 1)) :
    fullSimplexOfFacet hp k u j = 0 ↔ j = k := by sorry

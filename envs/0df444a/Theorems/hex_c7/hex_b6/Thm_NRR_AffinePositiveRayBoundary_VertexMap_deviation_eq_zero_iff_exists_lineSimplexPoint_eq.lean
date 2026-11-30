-- Prove2me | Theorems.hex_c7.hex_b6.Thm_NRR_AffinePositiveRayBoundary_VertexMap_deviation_eq_zero_iff_exists_lineSimplexPoint_eq
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.deviation_eq_zero_iff_exists_lineSimplexPoint_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:43.669029+00:00
-- url     : https://prove2.me/theorems/c7b6a842-5996-5ed3-983e-686b89b3bd20
-- title:
--   Vertex Map: deviation eq zero iff exists line Simplex Point eq
-- statement:
--   Exact classification of the deviation-zero simplex locus by feasible cofactor-line points.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1009-L1022
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1009-L1022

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.deviation_eq_zero_iff_exists_lineSimplexPoint_eq
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (w₀ w₁ : StandardSimplex p)
    (hw₀ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₀) q = 0) :
    (∀ q : Fin (p - 1), deviation hp (affineValue V w₁) q = 0) ↔
      ∃ t : Real, ∃ ht : LineFeasible hp V w₀ t,
        w₁ = lineSimplexPoint hp V w₀ t ht := by sorry

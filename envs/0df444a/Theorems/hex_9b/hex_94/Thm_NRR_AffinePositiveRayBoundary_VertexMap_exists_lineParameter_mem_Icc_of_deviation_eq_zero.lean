-- Prove2me | Theorems.hex_9b.hex_94.Thm_NRR_AffinePositiveRayBoundary_VertexMap_exists_lineParameter_mem_Icc_of_deviation_eq_zero
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.exists_lineParameter_mem_Icc_of_deviation_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:21.891366+00:00
-- url     : https://prove2.me/theorems/9b941a2e-520d-5d52-bc9a-4d4e4b211267
-- title:
--   Vertex Map: exists line Parameter mem Icc of deviation eq zero
-- statement:
--   Closed-interval form of the classification of all zero-deviation simplex points.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L926-L939
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L926-L939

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.exists_lineParameter_mem_Icc_of_deviation_eq_zero
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (w₀ w₁ : StandardSimplex p)
    (hw₀ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₀) q = 0)
    (hw₁ : ∀ q : Fin (p - 1), deviation hp (affineValue V w₁) q = 0) :
    ∃ t : Real,
      t ∈ Set.Icc (lowerParameter hp V hregular w₀)
        (upperParameter hp V hregular w₀) ∧
      ∃ ht : LineFeasible hp V w₀ t,
        w₁ = lineSimplexPoint hp V w₀ t ht := by sorry

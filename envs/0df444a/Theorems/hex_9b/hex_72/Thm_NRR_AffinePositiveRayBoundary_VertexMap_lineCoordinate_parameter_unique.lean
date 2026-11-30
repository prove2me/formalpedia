-- Prove2me | Theorems.hex_9b.hex_72.Thm_NRR_AffinePositiveRayBoundary_VertexMap_lineCoordinate_parameter_unique
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.lineCoordinate_parameter_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:11.271704+00:00
-- url     : https://prove2.me/theorems/9b722c6e-469a-5170-9c50-0091e7b835ef
-- title:
--   Vertex Map: line Coordinate parameter unique
-- statement:
--   The cofactor-line parameter is unique under facet regularity.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L942-L956
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L942-L956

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.lineCoordinate_parameter_unique
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p)
    {t₀ t₁ : Real}
    (hline : (fun k : Fin (p + 1) => lineCoordinate hp V w t₀ k) =
      fun k : Fin (p + 1) => lineCoordinate hp V w t₁ k) :
    t₀ = t₁ := by sorry

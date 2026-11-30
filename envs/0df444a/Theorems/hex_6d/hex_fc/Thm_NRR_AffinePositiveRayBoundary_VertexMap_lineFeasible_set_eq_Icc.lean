-- Prove2me | Theorems.hex_6d.hex_fc.Thm_NRR_AffinePositiveRayBoundary_VertexMap_lineFeasible_set_eq_Icc
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.lineFeasible_set_eq_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:20.267592+00:00
-- url     : https://prove2.me/theorems/6dfc9f1d-1d4d-525d-acce-01be94d718f8
-- title:
--   Vertex Map: line Feasible set eq Icc
-- statement:
--   Set-level form of the line--simplex interval classification.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L740-L747
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L740-L747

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.lineFeasible_set_eq_Icc
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (w : StandardSimplex p) :
    {t : Real | LineFeasible hp V w t} =
      Set.Icc (lowerParameter hp V hregular w)
        (upperParameter hp V hregular w) := by sorry

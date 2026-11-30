-- Prove2me | Theorems.hex_88.hex_5d.Thm_NRR_EMP_VariableBody_cellSet_measurableSet
-- name    : NRR.EMP.VariableBody.cellSet_measurableSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:31:26.267152+00:00
-- url     : https://prove2.me/theorems/885d153d-3da2-5e73-996c-3b03bac13c00
-- title:
--   Variable Body: cell Set measurable Set
-- statement:
--   Each restricted cell is measurable (it is compact, hence closed).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CellAreaContinuity.lean#L36-L40
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CellAreaContinuity.lean#L36-L40

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_30.hex_7e.Def_NRR_EMP_VariableBody_IndicatorStability
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
set_option autoImplicit true
open MeasureTheory Filter Topology
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}

theorem NRR.EMP.VariableBody.cellSet_measurableSet
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (cellSet hA C s w i) := by sorry

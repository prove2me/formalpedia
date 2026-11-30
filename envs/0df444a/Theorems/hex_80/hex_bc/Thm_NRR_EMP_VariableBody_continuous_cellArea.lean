-- Prove2me | Theorems.hex_80.hex_bc.Thm_NRR_EMP_VariableBody_continuous_cellArea
-- name    : NRR.EMP.VariableBody.continuous_cellArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:31:22.239219+00:00
-- url     : https://prove2.me/theorems/80bc6691-fea3-533c-a2a5-c6dd02602bcc
-- title:
--   Variable Body: continuous cell Area
-- statement:
--   **Joint continuity of the restricted power-cell area.** The area depends continuously on the
--   parent subbody, the configuration, and the weight vector.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CellAreaContinuity.lean#L68-L106
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CellAreaContinuity.lean#L68-L106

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

theorem NRR.EMP.VariableBody.continuous_cellArea
    (hA : 0 < A) (i : Fin n) :
    Continuous fun z :
        BodySpace K A × Config n × (Fin n → ℝ) =>
      cellArea hA z.1 z.2.1 z.2.2 i := by sorry

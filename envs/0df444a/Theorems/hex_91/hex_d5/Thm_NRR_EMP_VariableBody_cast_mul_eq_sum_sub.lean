-- Prove2me | Theorems.hex_91.hex_d5.Thm_NRR_EMP_VariableBody_cast_mul_eq_sum_sub
-- name    : NRR.EMP.VariableBody.cast_mul_eq_sum_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:32:51.330857+00:00
-- url     : https://prove2.me/theorems/91d5211f-b9fa-5184-8cc1-e5a0d6d39c30
-- title:
--   Variable Body: cast mul eq sum sub
-- statement:
--   **Normalized finite-family identity.** For a zero-sum weight vector, `(n : ℝ) * w i` equals the
--   sum over `j` of the pairwise differences `w i - w j`. Stated independently of power diagrams.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBounds.lean#L51-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBounds.lean#L51-L55

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.EMP.VariableBody.cast_mul_eq_sum_sub
    {w : Fin n → ℝ} (h : ∑ j, w j = 0) (i : Fin n) :
    (n : ℝ) * w i = ∑ j, (w i - w j) := by sorry

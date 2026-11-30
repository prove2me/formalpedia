-- Prove2me | Theorems.hex_56.hex_7a.Thm_NRR_EMP_VariableBody_WeightBox_range_val
-- name    : NRR.EMP.VariableBody.WeightBox.range_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:53:07.555184+00:00
-- url     : https://prove2.me/theorems/567a38aa-d61a-4ab1-9e6a-a2034b0e4a6f
-- title:
--   Weight Box: range val
-- statement:
--   The range of the coordinate projection is exactly the defining set of the weight box.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBox.lean#L60-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBox.lean#L60-L64

import Mathlib
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
open NRR.EMP.VariableBody.WeightBox
variable {n : ℕ} {M : ℝ}

theorem NRR.EMP.VariableBody.WeightBox.range_val :
    (Set.range fun w : WeightBox n M => (w : Fin n → ℝ)) = {w : Fin n → ℝ | ∀ i, |w i| ≤ M} := by sorry

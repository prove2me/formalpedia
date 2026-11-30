-- Prove2me | Theorems.hex_d7.hex_44.Thm_NRR_EMP_normalizeWeight_apply
-- name    : NRR.EMP.normalizeWeight_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:31:57.03116+00:00
-- url     : https://prove2.me/theorems/d744af7d-4627-59de-91a0-2095f49b03d5
-- title:
--   EMP: normalize Weight apply
-- statement:
--   The EMP construction uses the normalize Weight apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L55-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L55-L56

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.normalizeWeight_apply (w : Fin n → ℝ) (i : Fin n) :
    normalizeWeight w i = w i - EMP.weightMean w := by sorry

attribute [defeq] NRR.EMP.normalizeWeight_apply

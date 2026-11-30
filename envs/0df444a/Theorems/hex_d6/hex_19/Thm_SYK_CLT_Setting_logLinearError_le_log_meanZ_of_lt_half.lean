-- Prove2me | Theorems.hex_d6.hex_19.Thm_SYK_CLT_Setting_logLinearError_le_log_meanZ_of_lt_half
-- name    : SYK.CLT.Setting.logLinearError_le_log_meanZ_of_lt_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:06:11.565442+00:00
-- url     : https://prove2.me/theorems/d6199e8d-4b9d-544c-98c8-40284b6e2021
-- title:
--   Setting: log Linear Error le log mean Z of lt half
-- statement:
--   The Setting construction uses the log Linear Error le log mean Z of lt half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean#L57-L62
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean#L57-L62

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.CLT

theorem SYK.CLT.Setting.logLinearError_le_log_meanZ_of_lt_half {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q)
    (hhalf : S.Y β n g < (1 / 2 : ℝ)) :
    S.logLinearError β n g ≤ Real.log (S.meanZ β n) := by sorry

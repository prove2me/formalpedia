-- Prove2me | Theorems.hex_9a.hex_8e.Thm_SYK_CLT_Setting_logLinearError_le_sq_of_half_le
-- name    : SYK.CLT.Setting.logLinearError_le_sq_of_half_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:06:03.738649+00:00
-- url     : https://prove2.me/theorems/9a8ee938-b01f-5520-a3ff-4d47828741b8
-- title:
--   Setting: log Linear Error le sq of half le
-- statement:
--   The Setting construction uses the log Linear Error le sq of half le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean#L51-L55
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean#L51-L55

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

theorem SYK.CLT.Setting.logLinearError_le_sq_of_half_le {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q)
    (hhalf : (1 / 2 : ℝ) ≤ S.Y β n g) :
    S.logLinearError β n g ≤ 2 * (S.Y β n g - 1) ^ 2 := by sorry

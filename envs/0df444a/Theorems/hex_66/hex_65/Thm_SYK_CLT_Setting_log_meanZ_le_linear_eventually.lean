-- Prove2me | Theorems.hex_66.hex_65.Thm_SYK_CLT_Setting_log_meanZ_le_linear_eventually
-- name    : SYK.CLT.Setting.log_meanZ_le_linear_eventually
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:06:27.397378+00:00
-- url     : https://prove2.me/theorems/666517f5-b80e-5f63-9001-cea2c9bdaf6f
-- title:
--   Setting: log mean Z le linear eventually
-- statement:
--   The permitted annealed pressure limit gives the linear upper bound
--   needed on the small-`Y` event.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean#L103-L119
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean#L103-L119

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

theorem SYK.CLT.Setting.log_meanZ_le_linear_eventually {q : ℕ} (S : Setting q)
    (hFE : AnnealedInput q S) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      Real.log (S.meanZ β n) ≤ C * (S.N n : ℝ) := by sorry

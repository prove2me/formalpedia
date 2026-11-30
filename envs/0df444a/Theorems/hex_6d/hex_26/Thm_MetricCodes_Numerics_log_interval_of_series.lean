-- Prove2me | Theorems.hex_6d.hex_26.Thm_MetricCodes_Numerics_log_interval_of_series
-- name    : MetricCodes.Numerics.log_interval_of_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:29.434958+00:00
-- url     : https://prove2.me/theorems/6d26f47d-b5ae-4ba2-a40f-b5dc542036a0
-- title:
--   MetricCodes.Numerics.log_interval_of_series
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
noncomputable section
open scoped BigOperators
open MetricCodes.Numerics

theorem MetricCodes.Numerics.log_interval_of_series {r x lo hi : ℝ} (m : ℕ)
    (hx : 0 ≤ x) (hx' : x < 1)
    (hr : (1 + x) / (1 - x) = r)
    (hlo : lo < logSeriesLower x m)
    (hhi : logSeriesUpper x m < hi) :
    lo < Real.log r ∧ Real.log r < hi := by sorry

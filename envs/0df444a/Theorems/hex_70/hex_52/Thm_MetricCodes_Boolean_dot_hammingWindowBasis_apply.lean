-- Prove2me | Theorems.hex_70.hex_52.Thm_MetricCodes_Boolean_dot_hammingWindowBasis_apply
-- name    : MetricCodes.Boolean.dot_hammingWindowBasis_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:18.697767+00:00
-- url     : https://prove2.me/theorems/70525a8e-969a-4217-82f7-087cd74e5c0f
-- title:
--   MetricCodes.Boolean.dot_hammingWindowBasis_apply
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
noncomputable section
open scoped BigOperators Matrix
open MetricCodes.Boolean
variable {n : ℕ}

theorem MetricCodes.Boolean.dot_hammingWindowBasis_apply
    (n k L : ℕ) (Q : HammingWindowIndex n k L)
    (f : Function n) :
    dot (hammingWindowBasis n k L Q) f = f Q.2.val := by sorry

-- Prove2me | Theorems.hex_d0.hex_14.Thm_MetricCodes_Johnson_card_le_shellCodeNumber
-- name    : MetricCodes.Johnson.card_le_shellCodeNumber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:23.310643+00:00
-- url     : https://prove2.me/theorems/d01411f6-1f00-48f0-863b-513f955955cd
-- title:
--   MetricCodes.Johnson.card_le_shellCodeNumber
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open MetricCodes.Johnson
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

theorem MetricCodes.Johnson.card_le_shellCodeNumber {n w d : ℕ}
    (C : Finset (BinaryWord n))
    (hweight : C ⊆ weightShell n w) (hC : IsBinaryCode d C) :
    C.card ≤ shellCodeNumber n w d := by sorry

-- Prove2me | Theorems.hex_6f.hex_ed.Thm_PermanentFormulaLowerBound_four_mul_clog_two_lt_self
-- name    : PermanentFormulaLowerBound.four_mul_clog_two_lt_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:43.235103+00:00
-- url     : https://prove2.me/theorems/6fed0ae1-899a-42a0-ac53-72d1524c128d
-- title:
--   PermanentFormulaLowerBound.four_mul_clog_two_lt_self
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentFormulaLowerBound
universe u v w
open scoped BigOperators Kronecker Matrix IntermediateField.algebraAdjoinAdjoin

theorem PermanentFormulaLowerBound.four_mul_clog_two_lt_self {n : ℕ} (hn : 32 ≤ n) :
    4 * Nat.clog 2 n < n := by sorry

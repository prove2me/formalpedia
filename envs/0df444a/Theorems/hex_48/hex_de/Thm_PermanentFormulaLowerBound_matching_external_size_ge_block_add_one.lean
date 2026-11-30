-- Prove2me | Theorems.hex_48.hex_de.Thm_PermanentFormulaLowerBound_matching_external_size_ge_block_add_one
-- name    : PermanentFormulaLowerBound.matching_external_size_ge_block_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:43.235103+00:00
-- url     : https://prove2.me/theorems/48de0cc2-f019-4776-be69-e730fa23f2e6
-- title:
--   PermanentFormulaLowerBound.matching_external_size_ge_block_add_one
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

theorem PermanentFormulaLowerBound.matching_external_size_ge_block_add_one {n : ℕ} (hn : 32 ≤ n) :
    2 * Nat.clog 2 n + 1 ≤ n - 2 * Nat.clog 2 n := by sorry

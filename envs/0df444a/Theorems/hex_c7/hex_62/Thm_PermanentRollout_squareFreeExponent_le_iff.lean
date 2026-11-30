-- Prove2me | Theorems.hex_c7.hex_62.Thm_PermanentRollout_squareFreeExponent_le_iff
-- name    : PermanentRollout.squareFreeExponent_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.904517+00:00
-- url     : https://prove2.me/theorems/c762bad7-cc92-4cdb-9538-32ed5e1f9c17
-- title:
--   PermanentRollout.squareFreeExponent_le_iff
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.squareFreeExponent_le_iff {ι : Type*}
    (left right : Finset ι) :
    squareFreeExponent left ≤ squareFreeExponent right ↔ left ⊆ right := by sorry

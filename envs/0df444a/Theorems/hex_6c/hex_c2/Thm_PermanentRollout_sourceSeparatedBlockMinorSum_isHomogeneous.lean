-- Prove2me | Theorems.hex_6c.hex_c2.Thm_PermanentRollout_sourceSeparatedBlockMinorSum_isHomogeneous
-- name    : PermanentRollout.sourceSeparatedBlockMinorSum_isHomogeneous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:40.650338+00:00
-- url     : https://prove2.me/theorems/6cc2fda5-1020-415d-8940-53a1741eac31
-- title:
--   PermanentRollout.sourceSeparatedBlockMinorSum_isHomogeneous
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators
noncomputable section

theorem PermanentRollout.sourceSeparatedBlockMinorSum_isHomogeneous
    (n d : ℕ) (weight : Fin (blockCount n d) → ℂ) :
    (sourceSeparatedBlockMinorSum n d weight).IsHomogeneous d := by sorry

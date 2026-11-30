-- Prove2me | Theorems.hex_c0.hex_5d.Thm_PermanentRollout_square_le_six_mul_blockVariables
-- name    : PermanentRollout.square_le_six_mul_blockVariables
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:38.420988+00:00
-- url     : https://prove2.me/theorems/c05d5bed-cebb-4e1e-9278-a03d9ce4fa22
-- title:
--   PermanentRollout.square_le_six_mul_blockVariables
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout

theorem PermanentRollout.square_le_six_mul_blockVariables {n d : ℕ} (hd : 3 ≤ d)
    (hn : 6 * blockWidth d ≤ n) : n ^ 2 ≤ 6 * blockVariables n d := by sorry

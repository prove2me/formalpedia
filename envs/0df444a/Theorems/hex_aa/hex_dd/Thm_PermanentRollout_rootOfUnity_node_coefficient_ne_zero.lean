-- Prove2me | Theorems.hex_aa.hex_dd.Thm_PermanentRollout_rootOfUnity_node_coefficient_ne_zero
-- name    : PermanentRollout.rootOfUnity_node_coefficient_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:38.420988+00:00
-- url     : https://prove2.me/theorems/aadd4655-495e-4270-9331-79473e9842e1
-- title:
--   PermanentRollout.rootOfUnity_node_coefficient_ne_zero
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.rootOfUnity_node_coefficient_ne_zero (d : ℕ) :
    ((-1 : ℂ) ^ (d + 1) * (2 : ℂ) ^ d) ≠ 0 := by sorry

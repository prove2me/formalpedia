-- Prove2me | Theorems.hex_a1.hex_a5.Thm_PermanentRollout_squareZeroCoefficient_squareZeroBlockSum_pow
-- name    : PermanentRollout.squareZeroCoefficient_squareZeroBlockSum_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.904517+00:00
-- url     : https://prove2.me/theorems/a1a597af-fa78-4b4d-a9a6-dc270512905d
-- title:
--   PermanentRollout.squareZeroCoefficient_squareZeroBlockSum_pow
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.squareZeroCoefficient_squareZeroBlockSum_pow (r : ℕ)
    (rows block : Finset (Fin r)) (degree : ℕ) :
    squareZeroCoefficient r rows (squareZeroBlockSum r block ^ degree) =
      if rows ⊆ block ∧ rows.card = degree then
        (degree.factorial : ℂ)
      else 0 := by sorry

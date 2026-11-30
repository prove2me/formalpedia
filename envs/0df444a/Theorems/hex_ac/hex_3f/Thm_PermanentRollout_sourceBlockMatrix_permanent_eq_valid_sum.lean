-- Prove2me | Theorems.hex_ac.hex_3f.Thm_PermanentRollout_sourceBlockMatrix_permanent_eq_valid_sum
-- name    : PermanentRollout.sourceBlockMatrix_permanent_eq_valid_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:38.420988+00:00
-- url     : https://prove2.me/theorems/ac3f9f65-2737-4a83-93b0-31f57bf8ef97
-- title:
--   PermanentRollout.sourceBlockMatrix_permanent_eq_valid_sum
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

theorem PermanentRollout.sourceBlockMatrix_permanent_eq_valid_sum
    {R : Type*} [CommSemiring R] (r s d : ℕ)
    (X : Matrix (Fin r) (Fin s) R)
    (U : Matrix (Fin r) (Fin (r - d)) R) :
    rectangularPermanent (sourceBlockMatrix r s d X U) =
      ∑ matching : SourceBlockValidMatching r s d,
        sourceBlockMatchingWeight r s d X U matching.val := by sorry

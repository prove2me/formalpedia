-- Prove2me | Theorems.hex_87.hex_33.Thm_PermanentRollout_sourceBlockMatchingOf_weight
-- name    : PermanentRollout.sourceBlockMatchingOf_weight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:38.420988+00:00
-- url     : https://prove2.me/theorems/8733e9ce-a8d6-4e1d-a8e1-155c850ed2a3
-- title:
--   PermanentRollout.sourceBlockMatchingOf_weight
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

theorem PermanentRollout.sourceBlockMatchingOf_weight
    {R : Type*} [CommSemiring R] (r s d : ℕ)
    (X : Matrix (Fin r) (Fin s) R)
    (U : Matrix (Fin r) (Fin (r - d)) R)
    (I : Finset (Fin r)) (J : Finset (Fin s))
    (variableMatching : I ≃ J)
    (constantMatching : {row : Fin r // row ∉ I} ≃ Fin (r - d))
    (onesMatching : Fin (s - d) ≃ {column : Fin s // column ∉ J}) :
    (∏ row, sourceBlockMatrix r s d X U row
      (sourceBlockMatchingOf r s d I J
        variableMatching constantMatching onesMatching row)) =
      (∏ row : I, X row.val (variableMatching row).val) *
        (∏ row : {row : Fin r // row ∉ I},
          U row.val (constantMatching row)) := by sorry

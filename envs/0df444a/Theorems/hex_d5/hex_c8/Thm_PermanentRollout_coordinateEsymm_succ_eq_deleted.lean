-- Prove2me | Theorems.hex_d5.hex_c8.Thm_PermanentRollout_coordinateEsymm_succ_eq_deleted
-- name    : PermanentRollout.coordinateEsymm_succ_eq_deleted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:34.673665+00:00
-- url     : https://prove2.me/theorems/d5c85aa8-f7dd-41d8-b1c1-3f334cd6859d
-- title:
--   PermanentRollout.coordinateEsymm_succ_eq_deleted
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.coordinateEsymm_succ_eq_deleted {t : ℕ}
    (u : Fin t → ℂ) (i : Fin t) (q : ℕ) :
    coordinateEsymm u (q + 1) =
      deletedCoordinateEsymm u i (q + 1) +
        u i * deletedCoordinateEsymm u i q := by sorry

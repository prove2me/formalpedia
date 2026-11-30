-- Prove2me | Theorems.hex_95.hex_d9.Thm_PermanentRollout_partitionIncidenceGlobalEquationRemainder_outer_totalDegree_aux
-- name    : PermanentRollout.partitionIncidenceGlobalEquationRemainder_outer_totalDegree_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.904517+00:00
-- url     : https://prove2.me/theorems/95d99c48-f7cf-406e-8ba9-7dabdeee6409
-- title:
--   PermanentRollout.partitionIncidenceGlobalEquationRemainder_outer_totalDegree_aux
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.partitionIncidenceGlobalEquationRemainder_outer_totalDegree_aux
    (t s d : ℕ) (a : Fin s) (i : Fin t) :
    (partitionIncidenceGlobalColumnLift t s d
      (partitionIncidenceGlobalEquationRemainder t s d a i)).totalDegree ≤
      d - 2 := by sorry

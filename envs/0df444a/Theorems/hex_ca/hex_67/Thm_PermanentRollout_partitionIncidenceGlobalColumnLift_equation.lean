-- Prove2me | Theorems.hex_ca.hex_67.Thm_PermanentRollout_partitionIncidenceGlobalColumnLift_equation
-- name    : PermanentRollout.partitionIncidenceGlobalColumnLift_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.173076+00:00
-- url     : https://prove2.me/theorems/ca6729a1-af02-4401-b233-84f7b004d664
-- title:
--   PermanentRollout.partitionIncidenceGlobalColumnLift_equation
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.partitionIncidenceGlobalColumnLift_equation
    (t s d : ℕ) (a : Fin s) (i : Fin t) :
    partitionIncidenceGlobalColumnLift t s d
      (partitionIncidenceEquation t s d a i) =
      incidenceUniversalPartitionDerivative d i
        (partitionIncidenceGlobalUniversalParameter t s d)
        (fun row : Fin t => (a, row)) := by sorry

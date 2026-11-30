-- Prove2me | Theorems.hex_72.hex_58.Thm_PermanentRollout_blockIncidenceSingleBlockInclusion_mk
-- name    : PermanentRollout.blockIncidenceSingleBlockInclusion_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.904517+00:00
-- url     : https://prove2.me/theorems/725844ad-7b9b-4dab-aa70-58f324c877f9
-- title:
--   PermanentRollout.blockIncidenceSingleBlockInclusion_mk
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.blockIncidenceSingleBlockInclusion_mk
    (b t s d : ℕ) (block : Fin b)
    (p : MvPolynomial (IncidenceCoordinate t s) ℂ) :
    blockIncidenceSingleBlockInclusion b t s d block
      (Ideal.Quotient.mk (partitionIncidenceIdeal t s d) p) =
      Ideal.Quotient.mk (blockIncidenceIdeal b t s d)
        (MvPolynomial.rename
          (fun z : IncidenceCoordinate t s => (block, z)) p) := by sorry

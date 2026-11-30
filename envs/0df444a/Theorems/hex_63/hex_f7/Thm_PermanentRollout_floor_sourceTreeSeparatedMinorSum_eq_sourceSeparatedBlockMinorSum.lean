-- Prove2me | Theorems.hex_63.hex_f7.Thm_PermanentRollout_floor_sourceTreeSeparatedMinorSum_eq_sourceSeparatedBlockMinorSum
-- name    : PermanentRollout.floor_sourceTreeSeparatedMinorSum_eq_sourceSeparatedBlockMinorSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:41.318807+00:00
-- url     : https://prove2.me/theorems/63f7407d-10d1-41c5-ab9e-c5e2d354437f
-- title:
--   PermanentRollout.floor_sourceTreeSeparatedMinorSum_eq_sourceSeparatedBlockMinorSum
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

theorem PermanentRollout.floor_sourceTreeSeparatedMinorSum_eq_sourceSeparatedBlockMinorSum
    (n d : ℕ) (tree : BlockTree (Fin (blockCount n d))) :
    MvPolynomial.rename
        (finProdFinEquiv :
          Fin (blockRows n d) × Fin (blockColumns n d) ≃
            Fin (blockVariables n d))
        (sourceTreeSeparatedMinorSum
          (blockCount n d) (blockWidth d) (blockColumns n d) d tree) =
      sourceSeparatedBlockMinorSum n d
        (sourceTreeBlockWeight (blockCount n d) d tree) := by sorry

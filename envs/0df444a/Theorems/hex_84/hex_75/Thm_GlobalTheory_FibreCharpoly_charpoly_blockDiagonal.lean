-- Prove2me | Theorems.hex_84.hex_75.Thm_GlobalTheory_FibreCharpoly_charpoly_blockDiagonal
-- name    : GlobalTheory.FibreCharpoly.charpoly_blockDiagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:37:34.479969+00:00
-- url     : https://prove2.me/theorems/84755781-3f51-4e60-914b-5282e30bfe6e
-- title:
--   Fibre Charpoly: charpoly block Diagonal
-- statement:
--   The Fibre Charpoly construction uses the charpoly block Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharmatrixBlockDiagonal.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharmatrixBlockDiagonal.lean#L16-L20

import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FibreCharpoly

theorem GlobalTheory.FibreCharpoly.charpoly_blockDiagonal {m o R : Type} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] [CommRing R] (B : o → Matrix m m R) :
    (Matrix.blockDiagonal B).charpoly = ∏ k, (B k).charpoly := by sorry

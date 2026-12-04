-- Prove2me | Theorems.hex_b6.hex_39.Thm_GlobalTheory_CharPair_FirstBlock_rowDer_detR
-- name    : GlobalTheory.CharPair.FirstBlock.rowDer_detR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:50.379037+00:00
-- url     : https://prove2.me/theorems/b639a7d2-e6da-5e5c-8977-3b8e15e281a5
-- title:
--   First Block: row Der det R
-- statement:
--   The First Block construction uses the row Der det R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionUpperLeftCommutesEmbedding.lean#L85-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionUpperLeftCommutesEmbedding.lean#L85-L98

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_78.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionUpperLeftCommutesEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.FirstBlock
variable {P Q R : ℕ}

theorem GlobalTheory.CharPair.FirstBlock.rowDer_detR (h : P ≤ R) (a a' : Fin P) :
    rowDer Q R a a' (detR P Q R h) = if a = a' then detR P Q R h else 0 := by sorry

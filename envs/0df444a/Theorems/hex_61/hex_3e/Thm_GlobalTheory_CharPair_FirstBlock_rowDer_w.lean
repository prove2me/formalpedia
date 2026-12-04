-- Prove2me | Theorems.hex_61.hex_3e.Thm_GlobalTheory_CharPair_FirstBlock_rowDer_w
-- name    : GlobalTheory.CharPair.FirstBlock.rowDer_w
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:28.580523+00:00
-- url     : https://prove2.me/theorems/613ee2f8-1741-514e-b601-3a952d2fb19f
-- title:
--   First Block: row Der w
-- statement:
--   The First Block construction uses the row Der w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionUpperLeftCommutesEmbedding.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionUpperLeftCommutesEmbedding.lean#L75-L78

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

theorem GlobalTheory.CharPair.FirstBlock.rowDer_w (a a' : Fin P) (b : Fin Q) (c : Fin R) :
    rowDer Q R a a' (X (Sum.inr b, Sum.inl c)) = 0 := by sorry

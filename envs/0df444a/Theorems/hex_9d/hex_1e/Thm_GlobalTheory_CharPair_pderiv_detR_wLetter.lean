-- Prove2me | Theorems.hex_9d.hex_1e.Thm_GlobalTheory_CharPair_pderiv_detR_wLetter
-- name    : GlobalTheory.CharPair.pderiv_detR_wLetter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:13:45.616797+00:00
-- url     : https://prove2.me/theorems/9d1eca0b-cab1-5f57-ac50-791836be325c
-- title:
--   Char Pair: pderiv det R w Letter
-- statement:
--   The Char Pair construction uses the pderiv det R w Letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionLowerRightCommutesEmbedding.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionLowerRightCommutesEmbedding.lean#L13-L22

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_45.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerRightCommutesEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
noncomputable section
open GlobalTheory GlobalTheory.CharPair
variable {P Q R : ℕ}

theorem GlobalTheory.CharPair.pderiv_detR_wLetter (h : P ≤ R) (b : Fin Q) (c : Fin R) :
    pderiv (Sum.inr b, Sum.inl c) (detR P Q R h) = 0 := by sorry

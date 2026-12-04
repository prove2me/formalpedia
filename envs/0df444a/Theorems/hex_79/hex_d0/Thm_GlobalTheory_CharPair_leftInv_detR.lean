-- Prove2me | Theorems.hex_79.hex_d0.Thm_GlobalTheory_CharPair_leftInv_detR
-- name    : GlobalTheory.CharPair.leftInv_detR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:13:36.228428+00:00
-- url     : https://prove2.me/theorems/79d0f3ea-627e-52e7-aa95-739656df5425
-- title:
--   Char Pair: left Inv det R
-- statement:
--   The Char Pair construction uses the left Inv det R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveRankEmbedding.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveRankEmbedding.lean#L24-L29

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_30.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveRankEmbedding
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

theorem GlobalTheory.CharPair.leftInv_detR (P Q R : ℕ) (h : P ≤ R) :
    aeval (leftInvVal P Q R) (detR P Q R h) = (1 : Mdl P Q) := by sorry

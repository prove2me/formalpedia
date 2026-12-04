-- Prove2me | Theorems.hex_da.hex_27.Thm_GlobalTheory_CharPair_embR_injective
-- name    : GlobalTheory.CharPair.embR_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:08:58.060044+00:00
-- url     : https://prove2.me/theorems/da276cf7-1048-5748-8e7f-dacd61704279
-- title:
--   Char Pair: emb R injective
-- statement:
--   The Char Pair construction uses the emb R injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveRankEmbedding.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveRankEmbedding.lean#L44-L45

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

theorem GlobalTheory.CharPair.embR_injective : ∀ (P Q R : ℕ) (h : P ≤ R) (k : ℕ), Function.Injective (embR P Q R h k) := by sorry

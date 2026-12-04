-- Prove2me | Theorems.hex_d8.hex_c2.Thm_GlobalTheory_CharPair_leftInv_embR
-- name    : GlobalTheory.CharPair.leftInv_embR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:13:36.438061+00:00
-- url     : https://prove2.me/theorems/d8c2a998-f13d-581d-8dd7-e816e3deb61e
-- title:
--   Char Pair: left Inv emb R
-- statement:
--   The Char Pair construction uses the left Inv emb R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveRankEmbedding.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveRankEmbedding.lean#L31-L42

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

theorem GlobalTheory.CharPair.leftInv_embR (P Q R : ℕ) (h : P ≤ R) (k : ℕ) (G : Mdl P Q) :
    aeval (leftInvVal P Q R) (embR P Q R h k G) = G := by sorry

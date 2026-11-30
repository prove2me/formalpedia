-- Prove2me | Theorems.hex_82.hex_d8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_EmbCard_finite_and_card_realEmbeddings_6442634bc7c9
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_EmbCard_finite_and_card_realEmbeddings_6442634bc7c9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:39.587113+00:00
-- url     : https://prove2.me/theorems/82d842dc-664c-53c2-bb3a-26ff194b99fb
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Emb Card finite and card real Embeddings 6442634bc7c9: P2 M Global Theory Companion Theory Hypotheses  Shintani Emb Card finite and card real E
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Emb Card finite and card real Embeddings 6442634bc7c9 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Emb Card finite and card real Embeddings 6442634bc7c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CardRealEmbeddingsEqFinrank.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CardRealEmbeddingsEqFinrank.lean#L8-L24

import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_b0.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CardRealEmbeddingsEqFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.EmbCard

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_EmbCard_finite_and_card_realEmbeddings_6442634bc7c9 (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    Finite (F →+* ℝ) ∧ Nat.card (F →+* ℝ) = Module.finrank ℚ F := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«EmbCard».«finite_and_card_realEmbeddings» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_EmbCard_finite_and_card_realEmbeddings_6442634bc7c9

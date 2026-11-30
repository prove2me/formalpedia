-- Prove2me | Theorems.hex_d4.hex_cd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Density_exists_place_eq_f59cacabac8b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Density_exists_place_eq_f59cacabac8b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:35.484163+00:00
-- url     : https://prove2.me/theorems/d4cd34e0-91e4-5c4b-9a2d-916a9a04ae1c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Density exists place eq f59cacabac8b: P2 M Global Theory Companion Theory Hypotheses  Shintani Density exists place eq f59cacabac8b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Density exists place eq f59cacabac8b construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Density exists place eq f59cacabac8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TotallyRealFieldDenseEmbeddings.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TotallyRealFieldDenseEmbeddings.lean#L40-L51

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_bd.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyRealFieldDenseEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Density

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Density_exists_place_eq_f59cacabac8b (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (σ : F →+* ℝ) :
    ∃ w : InfinitePlace F, InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) = σ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Density».«exists_place_eq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Density_exists_place_eq_f59cacabac8b

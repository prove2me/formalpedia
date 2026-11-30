-- Prove2me | Theorems.hex_50.hex_18.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_embedding_conePt_6627108449da
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_embedding_conePt_6627108449da
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:03:40.230005+00:00
-- url     : https://prove2.me/theorems/50189ff1-2801-47f8-a33b-b0181bfae81f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani embedding cone Pt 6627108449da: P2 M Global Theory Companion Theory Hypotheses  Shintani embedding cone Pt 6627108449da
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani embedding cone Pt 6627108449da construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani embedding cone Pt 6627108449da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L132-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L132-L138

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_embedding_conePt_6627108449da {r : ℕ} (σ : F →+* ℝ) (y : 𝓞 F) (v : Fin r → 𝓞 F) (m : Fin r → ℕ) :
    σ (conePt y v m : F) = σ (y : F) + ∑ i, σ (v i : F) * (m i : ℝ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«embedding_conePt» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_embedding_conePt_6627108449da

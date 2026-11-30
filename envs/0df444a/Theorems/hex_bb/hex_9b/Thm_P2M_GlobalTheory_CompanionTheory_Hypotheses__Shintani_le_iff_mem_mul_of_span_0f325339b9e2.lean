-- Prove2me | Theorems.hex_bb.hex_9b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_le_iff_mem_mul_of_span_0f325339b9e2
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_le_iff_mem_mul_of_span_0f325339b9e2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:09:41.145572+00:00
-- url     : https://prove2.me/theorems/bb9bc48a-b13b-5c30-9fee-b25f049042d4
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani le iff mem mul of span 0f325339b9e2: P2 M Global Theory Companion Theory Hypotheses  Shintani le iff mem mul of span 0f325339b9e2
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani le iff mem mul of span 0f325339b9e2 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani le iff mem mul of span 0f325339b9e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L94-L96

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_le_iff_mem_mul_of_span_0f325339b9e2 {I 𝔠 𝔟 : Ideal (𝓞 F)} (hb : 𝔟 ≠ ⊥) {x : 𝓞 F} (h : I * 𝔟 = Ideal.span {x}) :
    I ≤ 𝔠 ↔ x ∈ 𝔠 * 𝔟 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«le_iff_mem_mul_of_span» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_le_iff_mem_mul_of_span_0f325339b9e2

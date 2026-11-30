-- Prove2me | Theorems.hex_89.hex_05.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_summable_cast_mul_8845a48cd000
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_summable_cast_mul_8845a48cd000
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:45.681721+00:00
-- url     : https://prove2.me/theorems/8905132c-a39b-537f-9ed0-a451a933f7b9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity summable cast mul 8845a48cd000: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity summable cast mu
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity summable cast mul 8845a48cd000 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity summable cast mul 8845a48cd000 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AbelSummationByPartsWeights.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AbelSummationByPartsWeights.lean#L93-L101

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_dd.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelSummationByPartsWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.StepIdentity
variable {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_summable_cast_mul_8845a48cd000 {α : Type*} (w : α → ℚ) (K : ℝ) (hw : ∀ m, |(w m : ℝ)| ≤ K)
    {g : α → ℂ} (hg : Summable g) : Summable (fun m => (w m : ℂ) * g m) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«StepIdentity».«summable_cast_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_summable_cast_mul_8845a48cd000

-- Prove2me | Theorems.hex_91.hex_87.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_partialSum_of_zero_88679ee36495
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_partialSum_of_zero_88679ee36495
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:09:41.41577+00:00
-- url     : https://prove2.me/theorems/918706f5-5981-57da-9866-2140d36877da
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity partial Sum of zero 88679ee36495: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity partial Sum of
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity partial Sum of zero 88679ee36495 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity partial Sum of zero 88679ee36495 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AbelSummationByPartsWeights.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AbelSummationByPartsWeights.lean#L36-L38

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_partialSum_of_zero_88679ee36495 (i : Fin r) (v : (Fin r → ℕ) → ℚ) (m : Fin r → ℕ) (h : m i = 0) :
    partialSum i v m = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«StepIdentity».«partialSum_of_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_partialSum_of_zero_88679ee36495

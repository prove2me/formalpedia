-- Prove2me | Theorems.hex_78.hex_b4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_meanP_period_d760440f4c21
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_meanP_period_d760440f4c21
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:19:09.696759+00:00
-- url     : https://prove2.me/theorems/78b44c4e-d7a1-4e5e-82a0-803735e5a0c3
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var mean P period d760440f4c21: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var mean P period d760440f4c21
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var mean P period d760440f4c21 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var mean P period d760440f4c21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsPreserveOtherIndex.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsPreserveOtherIndex.lean#L49-L55

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_6e.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummationOperatorsPreserveOtherIndex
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.OtherVar
variable {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_meanP_period_d760440f4c21 {l : ℕ} {i k : Fin r} (h : k ≠ i) {v : (Fin r → ℕ) → ℚ}
    (hp : ∀ m, v (m + (Pi.single k l : Fin r → ℕ)) = v m) (m : Fin r → ℕ) :
    meanP l i v (m + (Pi.single k l : Fin r → ℕ)) = meanP l i v m := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«OtherVar».«meanP_period» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_meanP_period_d760440f4c21

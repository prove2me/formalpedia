-- Prove2me | Theorems.hex_60.hex_ab.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_Bop_zero_be206f253eda
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_Bop_zero_be206f253eda
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:15:39.193787+00:00
-- url     : https://prove2.me/theorems/60abcb06-553e-4742-833d-5e7ea93da074
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var Bop zero be206f253eda: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var Bop zero be206f253eda
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var Bop zero be206f253eda construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var Bop zero be206f253eda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsPreserveOtherIndex.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsPreserveOtherIndex.lean#L91-L99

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_Bop_zero_be206f253eda {l : ℕ} {i k : Fin r} (h : k ≠ i) {v : (Fin r → ℕ) → ℚ}
    (hz : ∀ m, ∑ e ∈ Finset.range l, v (m + (Pi.single k e : Fin r → ℕ)) = 0) (m : Fin r → ℕ) :
    ∑ e ∈ Finset.range l, Bop l i v (m + (Pi.single k e : Fin r → ℕ)) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«OtherVar».«Bop_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_Bop_zero_be206f253eda

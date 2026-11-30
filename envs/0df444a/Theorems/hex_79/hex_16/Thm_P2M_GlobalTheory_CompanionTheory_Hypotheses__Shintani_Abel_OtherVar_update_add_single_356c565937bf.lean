-- Prove2me | Theorems.hex_79.hex_16.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_update_add_single_356c565937bf
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_update_add_single_356c565937bf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:10:24.214896+00:00
-- url     : https://prove2.me/theorems/79164987-5739-53ca-a3bf-0023e19fe506
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var update add single 356c565937bf: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var update add single 356c56
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var update add single 356c565937bf construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var update add single 356c565937bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsPreserveOtherIndex.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsPreserveOtherIndex.lean#L20-L26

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_update_add_single_356c565937bf {i k : Fin r} (h : k ≠ i) (m : Fin r → ℕ) (e t : ℕ) :
    Function.update (m + (Pi.single k e : Fin r → ℕ)) i t = Function.update m i t + (Pi.single k e : Fin r → ℕ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«OtherVar».«update_add_single» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_update_add_single_356c565937bf

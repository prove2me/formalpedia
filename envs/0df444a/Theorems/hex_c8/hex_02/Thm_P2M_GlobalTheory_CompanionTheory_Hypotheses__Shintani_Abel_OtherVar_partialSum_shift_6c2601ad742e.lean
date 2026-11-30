-- Prove2me | Theorems.hex_c8.hex_02.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_partialSum_shift_6c2601ad742e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_partialSum_shift_6c2601ad742e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:18:41.180284+00:00
-- url     : https://prove2.me/theorems/c8026c72-920e-4faf-8936-68ba465345ec
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var partial Sum shift 6c2601ad742e: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var partial Sum shift 6c2601
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var partial Sum shift 6c2601ad742e construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var partial Sum shift 6c2601ad742e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsPreserveOtherIndex.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsPreserveOtherIndex.lean#L28-L33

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_partialSum_shift_6c2601ad742e {i k : Fin r} (h : k ≠ i) (v : (Fin r → ℕ) → ℚ) (m : Fin r → ℕ) (e : ℕ) :
    partialSum i v (m + (Pi.single k e : Fin r → ℕ)) =
      ∑ t ∈ Finset.range (m i), v (Function.update m i t + (Pi.single k e : Fin r → ℕ)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«OtherVar».«partialSum_shift» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_partialSum_shift_6c2601ad742e

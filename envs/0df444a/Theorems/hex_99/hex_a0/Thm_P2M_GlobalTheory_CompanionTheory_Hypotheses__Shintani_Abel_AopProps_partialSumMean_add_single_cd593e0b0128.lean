-- Prove2me | Theorems.hex_99.hex_a0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_AopProps_partialSumMean_add_single_cd593e0b0128
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_AopProps_partialSumMean_add_single_cd593e0b0128
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:08:31.539205+00:00
-- url     : https://prove2.me/theorems/99a06bcd-dc26-57d6-b16e-9c9aac942bf6
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Aop Props partial Sum Mean add single cd593e0b0128: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Aop Props partial Sum Me
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Aop Props partial Sum Mean add single cd593e0b0128 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Aop Props partial Sum Mean add single cd593e0b0128 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsBoundedGood.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsBoundedGood.lean#L49-L51

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_e0.hex_eb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurther
import Definitions.hex_2b.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummationOperatorsBoundedGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.AopProps
variable {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_AopProps_partialSumMean_add_single_cd593e0b0128 (l : ℕ) (i : Fin r) (v : (Fin r → ℕ) → ℚ) (m : Fin r → ℕ) (t : ℕ) :
    meanP l i v (m + (Pi.single i t : Fin r → ℕ)) = meanP l i v m := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«AopProps».«partialSumMean_add_single» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_AopProps_partialSumMean_add_single_cd593e0b0128

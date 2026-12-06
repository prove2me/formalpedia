-- Prove2me | Theorems.hex_56.hex_13.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_tsum_mem_of_denominator_0abbac4005de
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_tsum_mem_of_denominator_0abbac4005de
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:25.404812+00:00
-- url     : https://prove2.me/theorems/56138201-bff9-5d02-abcd-b316896e8784
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel tsum mem of denominator 0abbac4005de: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel tsum mem of denominator 0abbac4005de
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel tsum mem of denominator 0abbac4005de construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel tsum mem of denominator 0abbac4005de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeSeriesSpecialValueRational.lean#L36-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeSeriesSpecialValueRational.lean#L36-L57

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_f1.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeSeriesSpecialValueRational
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_tsum_mem_of_denominator_0abbac4005de {α : Type} (f : α → ℂ) (K l : ℕ) (hl : 0 < l)
    (hf : ∀ m, ∃ x : ℤ, ((l : ℂ) ^ K) * f m = (x : ℂ)) :
    ∃ (q : ℚ) (z : ℤ), ∑' m, f m = (q : ℂ) ∧ (l : ℚ) ^ K * q = z := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«tsum_mem_of_denominator» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_tsum_mem_of_denominator_0abbac4005de

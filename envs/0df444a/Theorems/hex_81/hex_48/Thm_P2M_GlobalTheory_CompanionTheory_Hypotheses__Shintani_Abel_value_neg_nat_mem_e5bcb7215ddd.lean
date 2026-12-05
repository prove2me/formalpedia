-- Prove2me | Theorems.hex_81.hex_48.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_value_neg_nat_mem_e5bcb7215ddd
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_value_neg_nat_mem_e5bcb7215ddd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:33.114005+00:00
-- url     : https://prove2.me/theorems/81480813-b6c2-521a-b3f6-1623cdfa87a0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel value neg nat mem e5bcb7215ddd: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel value neg nat mem e5bcb7215ddd
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel value neg nat mem e5bcb7215ddd construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel value neg nat mem e5bcb7215ddd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeSeriesSpecialValueRational.lean#L59-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeSeriesSpecialValueRational.lean#L59-L72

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_value_neg_nat_mem_e5bcb7215ddd : ∀ (ι : Type) [Fintype ι] (r : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ) (u : (Fin r → ℕ) → ℚ) (cs : List (Fin r)) (p K l : ℕ), 0 < l → (∀ m, ∃ z : ℤ, (l : ℚ) ^ K * u m = z) → (∀ m : Fin r → ℕ, ∃ z : ℤ, ∏ j, (b j + ∑ i, a j i * (m i : ℝ)) ^ p = (z : ℝ)) → ∃ (q : ℚ) (z : ℤ), ∑' m, (u m : ℂ) * DL cs (coneTerm a b (-(p : ℂ))) m = (q : ℂ) ∧ (l : ℚ) ^ K * q = z := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«value_neg_nat_mem» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_value_neg_nat_mem_e5bcb7215ddd

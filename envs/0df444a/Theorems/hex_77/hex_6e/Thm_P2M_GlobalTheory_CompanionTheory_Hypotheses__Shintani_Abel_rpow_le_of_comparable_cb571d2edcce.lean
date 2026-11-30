-- Prove2me | Theorems.hex_77.hex_6e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_rpow_le_of_comparable_cb571d2edcce
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_rpow_le_of_comparable_cb571d2edcce
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:40.838257+00:00
-- url     : https://prove2.me/theorems/776e86dc-1b04-5dbc-82cc-92b5c955163f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel rpow le of comparable cb571d2edcce: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel rpow le of comparable cb571d2edcce
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel rpow le of comparable cb571d2edcce construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel rpow le of comparable cb571d2edcce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDerivativeGrowthBound.lean#L41-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDerivativeGrowthBound.lean#L41-L74

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_77.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesDerivativeGrowthBound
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_rpow_le_of_comparable_cb571d2edcce (c C T : ℝ) (hc : 0 < c) (hC : 0 < C) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L E t D : ℝ, 1 ≤ E → c * E ≤ L → L ≤ C * E → |t| ≤ T → t ≤ D →
      L ^ t ≤ K * E ^ D := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«rpow_le_of_comparable» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_rpow_le_of_comparable_cb571d2edcce

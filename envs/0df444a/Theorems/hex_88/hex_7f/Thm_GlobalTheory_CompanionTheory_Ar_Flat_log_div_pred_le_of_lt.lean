-- Prove2me | Theorems.hex_88.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_log_div_pred_le_of_lt
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.log_div_pred_le_of_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:04:13.417799+00:00
-- url     : https://prove2.me/theorems/887ffdea-1b39-41c7-a8ea-f04f613c95be
-- title:
--   Flat: log div pred le of lt
-- statement:
--   The Flat construction uses the log div pred le of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumLogPrimeDivPredBound.lean#L6-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumLogPrimeDivPredBound.lean#L6-L34

import Mathlib
import Definitions.hex_de.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogDivPredLe
import Definitions.hex_a6.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogPrimeDivPredBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.log_div_pred_le_of_lt (B p : ℕ) (hB : 128 ≤ B) (hp : B < p) (hL : 1 ≤ Real.log ((B : ℝ) + 1)) :
    Real.log p / ((p : ℝ) - 1) ≤ Real.log ((B : ℝ) + 1) / B := by sorry

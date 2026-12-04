-- Prove2me | Theorems.hex_bc.hex_ee.Thm_GlobalTheory_QLog_LogDiff_dIn_log
-- name    : GlobalTheory.QLog.LogDiff.dIn_log
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:10:38.064577+00:00
-- url     : https://prove2.me/theorems/bcee8496-2434-56bf-92a7-55f31aeaa658
-- title:
--   Log Diff: d In log
-- statement:
--   The Log Diff construction uses the d In log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiffCoeffsInIdealTopPowerSeriesLog.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiffCoeffsInIdealTopPowerSeriesLog.lean#L10-L22

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_71.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealTopPowerSeriesLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.QLog
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.LogDiff

theorem GlobalTheory.QLog.LogDiff.dIn_log : ∀ (B Q : Type) [CommRing B] [CommRing Q] [Algebra B Q] [Algebra ℚ Q],
    DIn (⊤ : Ideal B) (PowerSeries.log Q : MvPowerSeries Unit Q) := by sorry

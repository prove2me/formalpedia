-- Prove2me | Theorems.hex_99.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_logSin_eq
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Model.logSin_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:52:10.696289+00:00
-- url     : https://prove2.me/theorems/99fe56e6-905a-4ac3-85cf-017f575f276a
-- title:
--   Model: log Sin eq
-- statement:
--   The Model construction uses the log Sin eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L120-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L120-L141

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder

theorem GlobalTheory.CompanionTheory.Ar.PB.Model.logSin_eq {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.PosDef) {a b : ℂ} (hab : a ≠ b) :
    logSin G a b = Real.log ‖a - b‖ + (xiPot G a + xiPot G b) / 2 := by sorry

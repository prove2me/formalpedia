-- Prove2me | Theorems.hex_da.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_xiPot_one
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Model.xiPot_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:52:01.159398+00:00
-- url     : https://prove2.me/theorems/dad617ad-cc4a-4d9a-ae87-b6a4f35a94ad
-- title:
--   Model: xi Pot one
-- statement:
--   The Model construction uses the xi Pot one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L110-L113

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

theorem GlobalTheory.CompanionTheory.Ar.PB.Model.xiPot_one (a : ℂ) : xiPot 1 a = -Real.log (1 + ‖a‖ ^ 2) := by sorry

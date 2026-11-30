-- Prove2me | Theorems.hex_9f.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_gram_signature_two_one_det
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Model.gram_signature_two_one_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:10:29.246406+00:00
-- url     : https://prove2.me/theorems/9fe6a85e-7c98-4050-a2b0-51aff12a5192
-- title:
--   Model: gram signature two one det
-- statement:
--   The Model construction uses the gram signature two one det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L48-L49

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

theorem GlobalTheory.CompanionTheory.Ar.PB.Model.gram_signature_two_one_det (z : ℂ) : (gramOf (sigForm 2 1) !![1, 0; z, 1]).det = -1 := by sorry

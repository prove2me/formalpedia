-- Prove2me | Theorems.hex_d5.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_inFlagDomain_disc
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Model.inFlagDomain_disc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:51:46.231854+00:00
-- url     : https://prove2.me/theorems/d5b9c439-1b59-4923-89e8-a70445a8a43c
-- title:
--   Model: in Flag Domain disc
-- statement:
--   The Model construction uses the in Flag Domain disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L51-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L51-L67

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

theorem GlobalTheory.CompanionTheory.Ar.PB.Model.inFlagDomain_disc (z : ℂ) : InFlagDomain 2 1 !![1, 0; z, 1] ↔ ‖z‖ < 1 := by sorry

-- Prove2me | Theorems.hex_77.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_hermitian_two_form_re_pos
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Model.hermitian_two_form_re_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:10:20.093599+00:00
-- url     : https://prove2.me/theorems/77fb6721-a408-4c02-969a-589b98d8b977
-- title:
--   Model: hermitian two form re pos
-- statement:
--   The Model construction uses the hermitian two form re pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L115-L118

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

theorem GlobalTheory.CompanionTheory.Ar.PB.Model.hermitian_two_form_re_pos {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.PosDef) (a : ℂ) :
    0 < (herm2 G ![1, a] ![1, a]).re := by sorry

-- Prove2me | Theorems.hex_6c.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LogPeriodsModel_tate_T_ne
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel.tate_T_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:47:15.414072+00:00
-- url     : https://prove2.me/theorems/6cb60a19-db4a-4b7a-bf5f-728dfa207b7c
-- title:
--   Log Periods Model: tate T ne
-- statement:
--   The Log Periods Model construction uses the tate T ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/PInjective.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/PInjective.lean#L121-L124

import Mathlib
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_ac.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel
open Matrix Metric GroundTheory.Heights₂.Heights.Regular

theorem GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel.tate_T_ne : tate.T 0 ≠ LinearMap.id := by sorry

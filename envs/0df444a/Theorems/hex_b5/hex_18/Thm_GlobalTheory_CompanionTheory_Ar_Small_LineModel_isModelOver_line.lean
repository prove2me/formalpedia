-- Prove2me | Theorems.hex_b5.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_isModelOver_line
-- name    : GlobalTheory.CompanionTheory.Ar.Small.LineModel.isModelOver_line
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:49:09.266938+00:00
-- url     : https://prove2.me/theorems/b518f41a-4f28-5eb5-a0a0-2b46e51ad9b8
-- title:
--   Line Model: is Model Over line
-- statement:
--   The Line Model construction uses the is Model Over line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/HasMultiplierLine.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/HasMultiplierLine.lean#L102-L106

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.LineModel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel
open ProjLine

theorem GlobalTheory.CompanionTheory.Ar.Small.LineModel.isModelOver_line : IsModelOver (ι := GlobalTheory (Fin 2)) y ℚ 1 := by sorry

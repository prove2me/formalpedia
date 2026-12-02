-- Prove2me | Theorems.hex_96.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PieceModel_lineUnif_vol_lt_top
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel.lineUnif_vol_lt_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:26:58.593895+00:00
-- url     : https://prove2.me/theorems/960d3de6-c1ce-5c30-b098-b9b020f1f10e
-- title:
--   Piece Model: line Unif vol lt top
-- statement:
--   The Piece Model construction uses the line Unif vol lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/IsEmptyZeroPieces.lean#L101-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/IsEmptyZeroPieces.lean#L101-L111

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Definitions.hex_74.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEmptyZeroPieces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open GlobalTheory.CompanionTheory.Ar.PB.LineModel

theorem GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel.lineUnif_vol_lt_top : lineUnif.vol 0 < ⊤ := by sorry

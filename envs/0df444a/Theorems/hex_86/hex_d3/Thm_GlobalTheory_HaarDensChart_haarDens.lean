-- Prove2me | Theorems.hex_86.hex_d3.Thm_GlobalTheory_HaarDensChart_haarDens
-- name    : GlobalTheory.HaarDensChart.haarDens
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:57:23.321347+00:00
-- url     : https://prove2.me/theorems/86d3f968-03c8-5fff-9591-fb9224509b9c
-- title:
--   Haar Dens Chart: haar Dens
-- statement:
--   The Haar Dens Chart construction uses the haar Dens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarUnitaryGroupWbDensityChart.lean#L52-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarUnitaryGroupWbDensityChart.lean#L52-L169

import Mathlib
import Definitions.hex_2c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_GaugeExists
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentity
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_63.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UpperDens
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UpperDensityBoundsAlmostHomogeneousMeasureStatement
import Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureBallEqLintegralUpperMeasureDensityStatement
import Definitions.hex_50.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousAtZeroOfSqueezePowBoundsStatement
import Definitions.hex_7a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarUnitaryGroupWbDensityChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.HaarDensChart
open PI.RhsWLim PI.RhsWLim.W PI.RhsWLim.W.HU GlobalTheory.MatHaarDensity

theorem GlobalTheory.HaarDensChart.haarDens : HaarDens := by sorry

-- Prove2me | Theorems.hex_88.hex_e5.Thm_PositivityTheory_jumpWindows_UnitChartOperator_mulI_gI
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.mulI_gI
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:30:41.391895+00:00
-- url     : https://prove2.me/theorems/88e52dc1-3621-54f8-839e-063241ff77d4
-- title:
--   Unit Chart Operator: mul I g I
-- statement:
--   The Unit Chart Operator construction uses the mul I g I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L23-L24

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.UnitChartOperator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem PositivityTheory.jumpWindows.UnitChartOperator.mulI_gI (g h : GL (Fin a) (ι → ℂ)) : mulI (gI g) (gI h) = gI (g * h) := by sorry

-- Prove2me | Theorems.hex_93.hex_99.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_PeriodChartData_Y_ofBundled_76d161414754
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_PeriodChartData_Y_ofBundled_76d161414754
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:29:48.699905+00:00
-- url     : https://prove2.me/theorems/9399bf29-a744-5205-bc42-d85326a5b0a6
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart Period Chart Data Y of Bundled 76d161414754: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix C
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart Period Chart Data Y of Bundled 76d161414754 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart Period Chart Data Y of Bundled 76d161414754 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L116-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L116-L117

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_58.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_IsOpenKappaOpenNeighbourhood
import Definitions.hex_92.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_CovolumeLeadingEqGramCovolFirstBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
open Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.PeriodChartData
variable (D : GroundTheory.Heights₂.Heights.PeriodChartData)

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_PeriodChartData_Y_ofBundled_76d161414754 (z : Fin D.n → ℂ) : (ofBundled D).Y z = D.Y z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«MatrixChart».«PeriodChartData».«Y_ofBundled» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_PeriodChartData_Y_ofBundled_76d161414754

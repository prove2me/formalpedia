-- Prove2me | Theorems.hex_94.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_PeriodChartData_bundle_u_873d7de1de1d
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_PeriodChartData_bundle_u_873d7de1de1d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:23:05.860804+00:00
-- url     : https://prove2.me/theorems/94b0683d-bbbe-58a7-8220-7d55bb002103
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart Period Chart Data bundle u 873d7de1de1d: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart Period Chart Data bundle u 873d7de1de1d construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart Period Chart Data bundle u 873d7de1de1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L156-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L156-L159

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
variable {n a g m k : ℕ} (D : PeriodChartData n a g m k)

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_PeriodChartData_bundle_u_873d7de1de1d (p : (Fin n → ℂ) × (Fin m → ℂ)) : D.bundle.u p = D.u p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«MatrixChart».«PeriodChartData».«bundle_u» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_PeriodChartData_bundle_u_873d7de1de1d

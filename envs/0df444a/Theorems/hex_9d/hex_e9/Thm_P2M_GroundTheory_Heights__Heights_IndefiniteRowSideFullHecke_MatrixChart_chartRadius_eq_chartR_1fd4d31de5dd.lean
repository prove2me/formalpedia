-- Prove2me | Theorems.hex_9d.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_chartRadius_eq_chartR_1fd4d31de5dd
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_chartRadius_eq_chartR_1fd4d31de5dd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:17:47.086934+00:00
-- url     : https://prove2.me/theorems/9de94671-f639-56f5-a364-285ad4b0cf19
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart chart Radius eq chart R 1fd4d31de5dd: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart ch
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart chart Radius eq chart R 1fd4d31de5dd construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart chart Radius eq chart R 1fd4d31de5dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L31-L33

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_chartRadius_eq_chartR_1fd4d31de5dd {n a : ℕ} (h : a ≤ n) (z : Fin n → ℂ) :
    GroundTheory.Heights₂.Heights.chartRadius h z = chartR h z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«MatrixChart».«chartRadius_eq_chartR» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_chartRadius_eq_chartR_1fd4d31de5dd

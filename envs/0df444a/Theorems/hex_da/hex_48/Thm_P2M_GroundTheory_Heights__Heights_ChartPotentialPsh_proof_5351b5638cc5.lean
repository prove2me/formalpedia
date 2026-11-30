-- Prove2me | Theorems.hex_da.hex_48.Thm_P2M_GroundTheory_Heights__Heights_ChartPotentialPsh_proof_5351b5638cc5
-- name    : P2M_GroundTheory_Heights__Heights_ChartPotentialPsh_proof_5351b5638cc5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T13:09:42.59712+00:00
-- url     : https://prove2.me/theorems/da48ed55-6741-4f67-a348-691d963d1055
-- title:
--   P2 M Ground Theory Heights  Heights Chart Potential Psh proof 5351b5638cc5: P2 M Ground Theory Heights  Heights Chart Potential Psh proof 5351b5638cc5
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Potential Psh proof 5351b5638cc5 construction uses the P2 M Ground Theory Heights  Heights Chart Potential Psh proof 5351b5638cc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/PChartPotentialPsh.lean#L26-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/PChartPotentialPsh.lean#L26-L74

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_ba.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_StatementsPsh
import Definitions.hex_ea.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PshMean
import Definitions.hex_25.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PChartPotentialPsh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Metric Real MCPsh
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChartPotentialPsh_proof_5351b5638cc5 (hcont : LogDetGramContinuous.Statement)
    (hsub : LogDetGramSubmean.Statement) (hYc : ChartImagContinuous.Statement)
    (hmean : ChartImagMean.Statement) : ChartPotentialPsh.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartPotentialPsh».«proof» := P2M_GroundTheory_Heights__Heights_ChartPotentialPsh_proof_5351b5638cc5

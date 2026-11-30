-- Prove2me | Theorems.hex_5a.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_realIPForm_apply_86206b5f6152
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_realIPForm_apply_86206b5f6152
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:50.725373+00:00
-- url     : https://prove2.me/theorems/5ab740e5-14ba-4c87-bcaf-6b9a0ef7f30c
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart real IPForm apply 86206b5f6152: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart real IPF
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart real IPForm apply 86206b5f6152 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart real IPForm apply 86206b5f6152 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L343-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L343-L344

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_realIPForm_apply_86206b5f6152 {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ) (v w : Fin g → ℂ) :
    realIPForm Y v w = realIP Y v w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«MatrixChart».«realIPForm_apply» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_realIPForm_apply_86206b5f6152

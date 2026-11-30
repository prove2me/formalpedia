-- Prove2me | Theorems.hex_93.hex_be.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_add_65bcd63d6138
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_add_65bcd63d6138
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:17:40.767845+00:00
-- url     : https://prove2.me/theorems/93bec36a-c329-589b-8cf5-7ba2a1135738
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart int Vec C add 65bcd63d6138: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart int Vec C ad
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart int Vec C add 65bcd63d6138 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart int Vec C add 65bcd63d6138 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L257-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L257-L260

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_add_65bcd63d6138 {g : ℕ} (a b : Fin g → ℤ) :
    GroundTheory.Heights₂.Heights.intVecC (a + b) =
      GroundTheory.Heights₂.Heights.intVecC a + GroundTheory.Heights₂.Heights.intVecC b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«MatrixChart».«intVecC_add» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_add_65bcd63d6138

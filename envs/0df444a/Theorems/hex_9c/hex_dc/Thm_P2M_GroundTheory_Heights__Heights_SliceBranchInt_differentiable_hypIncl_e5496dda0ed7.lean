-- Prove2me | Theorems.hex_9c.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_SliceBranchInt_differentiable_hypIncl_e5496dda0ed7
-- name    : P2M_GroundTheory_Heights__Heights_SliceBranchInt_differentiable_hypIncl_e5496dda0ed7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:12:25.869996+00:00
-- url     : https://prove2.me/theorems/9cdc6d3e-c38f-5009-af77-6ae5640f1845
-- title:
--   P2 M Ground Theory Heights  Heights Slice Branch Int differentiable hyp Incl e5496dda0ed7: P2 M Ground Theory Heights  Heights Slice Branch Int differentiable hyp Incl e5496dda0ed7
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Branch Int differentiable hyp Incl e5496dda0ed7 construction uses the P2 M Ground Theory Heights  Heights Slice Branch Int differentiable hyp Incl e5496dda0ed7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBranchInt.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBranchInt.lean#L28-L34

import Mathlib
import Definitions.hex_be.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBranchInt
import Definitions.hex_01.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StParamChartInt
import Definitions.hex_f9.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchProperAtPoint
import Definitions.hex_30.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceImmersiveGeneral
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_9a.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBranchInt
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBranchInt
open ReciprocityTheory.AnForm.A (hypIncl)

theorem P2M_GroundTheory_Heights__Heights_SliceBranchInt_differentiable_hypIncl_e5496dda0ed7 {d : ℕ} : Differentiable ℂ (hypIncl : (Fin d → ℂ) → Fin (d + 1) → ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBranchInt».«differentiable_hypIncl» := P2M_GroundTheory_Heights__Heights_SliceBranchInt_differentiable_hypIncl_e5496dda0ed7

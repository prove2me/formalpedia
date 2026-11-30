-- Prove2me | Theorems.hex_b3.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_SliceDim_linForm_sub_one_not_mem_7080e8626a69
-- name    : P2M_GroundTheory_Heights__Heights_SliceDim_linForm_sub_one_not_mem_7080e8626a69
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:54.392991+00:00
-- url     : https://prove2.me/theorems/b39ce6d9-7115-54ca-b793-f395a4e18fb0
-- title:
--   P2 M Ground Theory Heights  Heights Slice Dim lin Form sub one not mem 7080e8626a69: P2 M Ground Theory Heights  Heights Slice Dim lin Form sub one not mem 7080e8626a69
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Dim lin Form sub one not mem 7080e8626a69 construction uses the P2 M Ground Theory Heights  Heights Slice Dim lin Form sub one not mem 7080e8626a69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceDim.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceDim.lean#L17-L22

import Mathlib
import Definitions.hex_af.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceDim
import Definitions.hex_7b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_MeasurableOfContinuousOnNeZero
import Definitions.hex_fd.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceDim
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
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_SliceDim_linForm_sub_one_not_mem_7080e8626a69 {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)}
    (hH : IsHomogIdeal J) (hJ : J ≠ ⊤) (ℓ : Fin n → ℂ) : linForm ℓ - 1 ∉ J := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceDim».«linForm_sub_one_not_mem» := P2M_GroundTheory_Heights__Heights_SliceDim_linForm_sub_one_not_mem_7080e8626a69

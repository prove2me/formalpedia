-- Prove2me | Theorems.hex_9b.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_ConeSliceSheetParam_eval_sup_span_562d253edb69
-- name    : P2M_GroundTheory_Heights__Heights_ConeSliceSheetParam_eval_sup_span_562d253edb69
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:15:24.379469+00:00
-- url     : https://prove2.me/theorems/9b8d80d8-68b1-5b4a-baf7-06b8d52a9bdc
-- title:
--   P2 M Ground Theory Heights  Heights Cone Slice Sheet Param eval sup span 562d253edb69: P2 M Ground Theory Heights  Heights Cone Slice Sheet Param eval sup span 562d253edb69
-- statement:
--   The P2 M Ground Theory Heights  Heights Cone Slice Sheet Param eval sup span 562d253edb69 construction uses the P2 M Ground Theory Heights  Heights Cone Slice Sheet Param eval sup span 562d253edb69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PConeSliceSheetParam.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PConeSliceSheetParam.lean#L19-L26

import Mathlib
import Definitions.hex_f4.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StConeSliceSheetParam
import Definitions.hex_a1.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDiscriminantSheetCover
import Definitions.hex_fd.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNullSmaller
import Definitions.hex_fd.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceDim
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_8c.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMassFinite
import Definitions.hex_c2.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeScaling
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeSliceSheetParam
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
open MvPolynomial MeasureTheory Matrix Set ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ConeSliceSheetParam

theorem P2M_GroundTheory_Heights__Heights_ConeSliceSheetParam_eval_sup_span_562d253edb69 {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {f : MvPolynomial (Fin n) ℂ}
    {x : Fin n → ℂ} (hJ : ∀ q ∈ J, eval x q = 0) (hf : eval x f = 0) :
    ∀ q ∈ J ⊔ Ideal.span {f}, eval x q = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ConeSliceSheetParam».«eval_sup_span» := P2M_GroundTheory_Heights__Heights_ConeSliceSheetParam_eval_sup_span_562d253edb69

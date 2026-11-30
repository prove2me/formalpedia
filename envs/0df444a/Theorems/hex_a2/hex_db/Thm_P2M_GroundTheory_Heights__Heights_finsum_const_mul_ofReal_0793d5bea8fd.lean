-- Prove2me | Theorems.hex_a2.hex_db.Thm_P2M_GroundTheory_Heights__Heights_finsum_const_mul_ofReal_0793d5bea8fd
-- name    : P2M_GroundTheory_Heights__Heights_finsum_const_mul_ofReal_0793d5bea8fd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:18.784568+00:00
-- url     : https://prove2.me/theorems/a2dbb00e-7b7f-5d92-b5cb-c53c3c0ab012
-- title:
--   P2 M Ground Theory Heights  Heights finsum const mul of Real 0793d5bea8fd: P2 M Ground Theory Heights  Heights finsum const mul of Real 0793d5bea8fd
-- statement:
--   The P2 M Ground Theory Heights  Heights finsum const mul of Real 0793d5bea8fd construction uses the P2 M Ground Theory Heights  Heights finsum const mul of Real 0793d5bea8fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceAbsIndep.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceAbsIndep.lean#L18-L28

import Mathlib
import Definitions.hex_17.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceAbsIndep
import Definitions.hex_4f.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StConeSheetGramLintegral
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_db.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConePolar
import Definitions.hex_9d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeChartGram
import Definitions.hex_b9.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeSheetArea
import Definitions.hex_01.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceAbsIndep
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
open MvPolynomial MeasureTheory Matrix Metric Set ComplexSets
open scoped ENNReal
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_finsum_const_mul_ofReal_0793d5bea8fd {α : Type*} (c : ℝ≥0∞) (hc : c ≠ 0) (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ᶠ x, c * ENNReal.ofReal (g x) = c * ENNReal.ofReal (∑ᶠ x, g x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«finsum_const_mul_ofReal» := P2M_GroundTheory_Heights__Heights_finsum_const_mul_ofReal_0793d5bea8fd

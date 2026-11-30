-- Prove2me | Theorems.hex_ad.hex_93.Thm_P2M_GroundTheory_Heights__Heights_gramVol_zero_map_fca5b67f9aec
-- name    : P2M_GroundTheory_Heights__Heights_gramVol_zero_map_fca5b67f9aec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:17.937536+00:00
-- url     : https://prove2.me/theorems/ad93eb19-e86f-5fc2-939d-87d116c4d7db
-- title:
--   P2 M Ground Theory Heights  Heights gram Vol zero map fca5b67f9aec: P2 M Ground Theory Heights  Heights gram Vol zero map fca5b67f9aec
-- statement:
--   The P2 M Ground Theory Heights  Heights gram Vol zero map fca5b67f9aec construction uses the P2 M Ground Theory Heights  Heights gram Vol zero map fca5b67f9aec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceAbsIndep.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceAbsIndep.lean#L30-L36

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

theorem P2M_GroundTheory_Heights__Heights_gramVol_zero_map_fca5b67f9aec {e n : ℕ} (y : Fin e → ℂ) :
    gramVol (fun _ : Fin e → ℂ => (0 : Fin n → ℂ)) y = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«gramVol_zero_map» := P2M_GroundTheory_Heights__Heights_gramVol_zero_map_fca5b67f9aec

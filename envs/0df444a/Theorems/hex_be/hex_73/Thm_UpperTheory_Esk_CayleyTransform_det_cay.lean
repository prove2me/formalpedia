-- Prove2me | Theorems.hex_be.hex_73.Thm_UpperTheory_Esk_CayleyTransform_det_cay
-- name    : UpperTheory.Esk.CayleyTransform.det_cay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:05:20.356479+00:00
-- url     : https://prove2.me/theorems/be73d5a8-37c6-4507-b9b0-8be3c218be34
-- title:
--   Cayley Transform: det cay
-- statement:
--   The Cayley Transform construction uses the det cay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CayleyTransformProof.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CayleyTransformProof.lean#L29-L31

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_ee.hex_e3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_CayleyTransformProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Complex Metric
open scoped ComplexConjugate Real
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CayleyTransform

theorem UpperTheory.Esk.CayleyTransform.det_cay (c : ℂ) :
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det = normSq c := by sorry

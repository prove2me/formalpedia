-- Prove2me | Theorems.hex_75.hex_ba.Thm_UpperTheory_Esk_CayleyTransform_injOn_cay
-- name    : UpperTheory.Esk.CayleyTransform.injOn_cay
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:07:13.845055+00:00
-- url     : https://prove2.me/theorems/75ba4a6f-9e0c-41bc-99a3-9efca7f052c1
-- title:
--   Cayley Transform: inj On cay
-- statement:
--   The Cayley Transform construction uses the inj On cay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CayleyTransformProof.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CayleyTransformProof.lean#L64-L71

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

theorem UpperTheory.Esk.CayleyTransform.injOn_cay : InjOn cay (ball (0 : ℂ) 1) := by sorry

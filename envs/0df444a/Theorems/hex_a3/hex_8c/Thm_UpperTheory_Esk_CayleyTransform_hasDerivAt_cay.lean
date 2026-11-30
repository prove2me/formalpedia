-- Prove2me | Theorems.hex_a3.hex_8c.Thm_UpperTheory_Esk_CayleyTransform_hasDerivAt_cay
-- name    : UpperTheory.Esk.CayleyTransform.hasDerivAt_cay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:05:12.668437+00:00
-- url     : https://prove2.me/theorems/a38cb2c0-f17d-52a3-bcc9-00fd8efcd529
-- title:
--   Cayley Transform: has Deriv At cay
-- statement:
--   The Cayley Transform construction uses the has Deriv At cay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CayleyTransformProof.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CayleyTransformProof.lean#L19-L27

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

theorem UpperTheory.Esk.CayleyTransform.hasDerivAt_cay (w : ℂ) (hw : w ≠ 1) : HasDerivAt cay (2 * Complex.I / (1 - w) ^ 2) w := by sorry

-- Prove2me | Theorems.hex_bf.hex_8c.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_F_eq
-- name    : UpperTheory.Esk.HalfPlaneMeasureLemmas.F_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:08:17.723824+00:00
-- url     : https://prove2.me/theorems/bf8c680c-2901-4c3c-9b2b-0bdf2038727f
-- title:
--   Half Plane Measure Lemmas: F eq
-- statement:
--   The Half Plane Measure Lemmas construction uses the F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HalfPlaneMeasureInvariantProof.lean#L51-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HalfPlaneMeasureInvariantProof.lean#L51-L51

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_74.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HalfPlaneMeasureInvariantProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HalfPlaneMeasureLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.HalfPlaneMeasureLemmas.F_eq (g : GL (Fin 2) ℝ) (z : P) : F g (val z) = val (g • z) := by sorry

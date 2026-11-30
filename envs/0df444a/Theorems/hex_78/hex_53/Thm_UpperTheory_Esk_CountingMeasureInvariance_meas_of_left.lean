-- Prove2me | Theorems.hex_78.hex_53.Thm_UpperTheory_Esk_CountingMeasureInvariance_meas_of_left
-- name    : UpperTheory.Esk.CountingMeasureInvariance.meas_of_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:10:26.639159+00:00
-- url     : https://prove2.me/theorems/78530107-3e25-4978-ac13-e1b8660f9acb
-- title:
--   Counting Measure Invariance: meas of left
-- statement:
--   The Counting Measure Invariance construction uses the meas of left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CountingMeasureInvarianceProof.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CountingMeasureInvarianceProof.lean#L12-L17

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_9d.hex_15.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_CountingMeasureInvarianceProof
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CountingMeasureInvariance
variable {G Ω X : Type} [Group G] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Countable Ω]
  [MeasurableSpace X] [MulAction G Ω] [MulAction G X]

theorem UpperTheory.Esk.CountingMeasureInvariance.meas_of_left {f : Ω × X → ℝ} (hf : ∀ ω, Measurable fun x => f (ω, x)) : Measurable f := by sorry

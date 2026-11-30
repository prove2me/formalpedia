-- Prove2me | Theorems.hex_90.hex_9e.Thm_GlobalTheory_SchwInt_integrable_of_zero_outside
-- name    : GlobalTheory.SchwInt.integrable_of_zero_outside
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:02:45.613597+00:00
-- url     : https://prove2.me/theorems/909e97c3-e82b-4fc8-b178-97b683bcb676
-- title:
--   Schw Int: integrable of zero outside
-- statement:
--   The Schw Int construction uses the integrable of zero outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIteratedFDerivApply.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIteratedFDerivApply.lean#L6-L18

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwInt

theorem GlobalTheory.SchwInt.integrable_of_zero_outside {P E : Type} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] [SecondCountableTopology P] [NormedAddCommGroup E]
    (μ : Measure P) [IsFiniteMeasureOnCompacts μ] {f : P → E} (hf : Continuous f)
    {C : Set P} (hC : IsCompact C) (h0 : ∀ p ∉ C, f p = 0) : Integrable f μ := by sorry

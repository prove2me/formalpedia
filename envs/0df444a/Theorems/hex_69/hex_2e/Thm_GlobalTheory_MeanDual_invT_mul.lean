-- Prove2me | Theorems.hex_69.hex_2e.Thm_GlobalTheory_MeanDual_invT_mul
-- name    : GlobalTheory.MeanDual.invT_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:45:06.378132+00:00
-- url     : https://prove2.me/theorems/692e890b-e5c9-5b7c-a178-d172bd0d62a5
-- title:
--   Mean Dual: inv T mul
-- statement:
--   The Mean Dual construction uses the inv T mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetDetNormPos.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetDetNormPos.lean#L52-L55

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.MeanDual
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.MeanDual.invT_mul (g h : MatInf E j) : invT E j (g * h) = invT E j g * invT E j h := by sorry

-- Prove2me | Theorems.hex_99.hex_9d.Thm_GlobalTheory_MeanDual_measurableSet_detNorm_pos
-- name    : GlobalTheory.MeanDual.measurableSet_detNorm_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:18:54.084191+00:00
-- url     : https://prove2.me/theorems/999d7fcb-3bfa-4971-9872-3731986a98b6
-- title:
--   Mean Dual: measurable Set det Norm pos
-- statement:
--   The Mean Dual construction uses the measurable Set det Norm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetDetNormPos.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetDetNormPos.lean#L80-L81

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

theorem GlobalTheory.MeanDual.measurableSet_detNorm_pos : MeasurableSet {g : MatInf E j | 0 < detNorm E j g} := by sorry

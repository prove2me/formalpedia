-- Prove2me | Theorems.hex_72.hex_c8.Thm_GlobalTheory_MeanDual_invT_invT
-- name    : GlobalTheory.MeanDual.invT_invT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:31:22.607466+00:00
-- url     : https://prove2.me/theorems/72c8d86a-09c6-4f50-ab8c-fea065ffff9c
-- title:
--   Mean Dual: inv T inv T
-- statement:
--   The Mean Dual construction uses the inv T inv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetDetNormPos.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetDetNormPos.lean#L62-L66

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

theorem GlobalTheory.MeanDual.invT_invT {g : MatInf E j} (hg : 0 < detNorm E j g) : invT E j (invT E j g) = g := by sorry

-- Prove2me | Theorems.hex_4b.hex_f7.Thm_GlobalTheory_OrbitTerm_measurableSet_detNorm_pos
-- name    : GlobalTheory.OrbitTerm.measurableSet_detNorm_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:47:08.020651+00:00
-- url     : https://prove2.me/theorems/4bf7c808-dbab-4771-9ab4-18326d995de2
-- title:
--   Orbit Term: measurable Set det Norm pos
-- statement:
--   The Orbit Term construction uses the measurable Set det Norm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolEqOfAedisjoint.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolEqOfAedisjoint.lean#L55-L56

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E] {j : ℕ}

theorem GlobalTheory.OrbitTerm.measurableSet_detNorm_pos : MeasurableSet {g : MatInf E j | 0 < detNorm E j g} := by sorry

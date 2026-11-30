-- Prove2me | Theorems.hex_97.hex_d0.Thm_GlobalTheory_OrbitTerm_matInf_mul_assoc
-- name    : GlobalTheory.OrbitTerm.matInf_mul_assoc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:04:22.680059+00:00
-- url     : https://prove2.me/theorems/97d03ae8-e6e7-51aa-ac3f-6e5186f9907e
-- title:
--   Orbit Term: mat Inf mul assoc
-- statement:
--   The Orbit Term construction uses the mat Inf mul assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolEqOfAedisjoint.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolEqOfAedisjoint.lean#L22-L23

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

theorem GlobalTheory.OrbitTerm.matInf_mul_assoc (x y z : MatInf E j) : x * y * z = x * (y * z) := by sorry

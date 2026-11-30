-- Prove2me | Theorems.hex_aa.hex_a4.Thm_GlobalTheory_OrbitTerm_mul_mem_autGL
-- name    : GlobalTheory.OrbitTerm.mul_mem_autGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:04:53.48263+00:00
-- url     : https://prove2.me/theorems/aaa49455-969d-5c6b-b63f-94389fd1421f
-- title:
--   Orbit Term: mul mem aut GL
-- statement:
--   The Orbit Term construction uses the mul mem aut GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolEqOfAedisjoint.lean#L123-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolEqOfAedisjoint.lean#L123-L128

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

theorem GlobalTheory.OrbitTerm.mul_mem_autGL {Λ : Submodule (𝓞 E) (Fin j → E)} {x y : MatInf E j} (hx : x ∈ autGL E j Λ)
    (hy : y ∈ autGL E j Λ) : x * y ∈ autGL E j Λ := by sorry

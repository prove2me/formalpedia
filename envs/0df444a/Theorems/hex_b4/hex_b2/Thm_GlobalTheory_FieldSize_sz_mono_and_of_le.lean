-- Prove2me | Theorems.hex_b4.hex_b2.Thm_GlobalTheory_FieldSize_sz_mono_and_of_le
-- name    : GlobalTheory.FieldSize.sz_mono_and_of_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:34:51.222323+00:00
-- url     : https://prove2.me/theorems/b4b26e6d-6ca2-50a9-aaaa-3d49b00f4d12
-- title:
--   Field Size: sz mono and of le
-- statement:
--   The Field Size construction uses the sz mono and of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeMonotone.lean#L62-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeMonotone.lean#L62-L79

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.FieldSize
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped IntermediateField nonZeroDivisors

theorem GlobalTheory.FieldSize.sz_mono_and_of_le :
    (∀ (F : IntermediateField ℚ ℂ) (a b a' b' : ℝ), _root_.GlobalTheory.FieldSize.Sz F a b →
        a ≤ a' → b ≤ b' → _root_.GlobalTheory.FieldSize.Sz F a' b') ∧
      ∀ (F F' : IntermediateField ℚ ℂ) (a b : ℝ), F ≤ F' →
        _root_.GlobalTheory.FieldSize.Sz F' a b → _root_.GlobalTheory.FieldSize.Sz F a b := by sorry

-- Prove2me | Theorems.hex_6f.hex_9b.Thm_GlobalTheory_T_field_size_monotone
-- name    : GlobalTheory.T.field_size_monotone
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:37:56.991042+00:00
-- url     : https://prove2.me/theorems/6f9b7972-f3c4-59cb-83f1-5a43acbe0473
-- title:
--   T: field size monotone
-- statement:
--   The T construction uses the field size monotone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeMonotoneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeMonotoneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotone
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_a2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotoneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.field_size_monotone : (∀ (F : IntermediateField ℚ ℂ) (a b a' b' : ℝ), Sz F a b → a ≤ a' → b ≤ b' → Sz F a' b') ∧ ∀ (F F' : IntermediateField ℚ ℂ) (a b : ℝ), F ≤ F' → Sz F' a b → Sz F a b := by sorry

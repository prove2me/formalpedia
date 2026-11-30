-- Prove2me | Theorems.hex_49.hex_d4.Thm_GlobalTheory_T_field_size_adjoin_kth_root
-- name    : GlobalTheory.T.field_size_adjoin_kth_root
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:24:15.48218+00:00
-- url     : https://prove2.me/theorems/49d42e0c-b31f-592e-82d8-c42f593ddc10
-- title:
--   T: field size adjoin kth root
-- statement:
--   The T construction uses the field size adjoin kth root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeAdjoinKthRootStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeAdjoinKthRootStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ea.hex_66.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRoot
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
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

theorem GlobalTheory.T.field_size_adjoin_kth_root : ∀ (F : IntermediateField ℚ ℂ) (a b : ℝ) (k : ℕ) (y : F) (I : Submodule (𝓞 F) F) (z : ℂ), Sz F a b → 0 < k → y ≠ 0 → I ^ k = Submodule.span (𝓞 F) {y} → z ^ k = (y : ℂ) → Sz (F ⊔ ℚ⟮z⟯) (a + Real.log k) (b + Real.log k) := by sorry

-- Prove2me | Theorems.hex_af.hex_bc.Thm_GlobalTheory_FieldSize_sz_sup
-- name    : GlobalTheory.FieldSize.sz_sup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:36:30.844823+00:00
-- url     : https://prove2.me/theorems/afbc9334-4fa3-4648-a59a-e4d6fe89da07
-- title:
--   Field Size: sz sup
-- statement:
--   The Field Size construction uses the sz sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeSupAdd.lean#L55-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeSupAdd.lean#L55-L72

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_90.hex_29.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MapDifferentLeDifferentSupIntermediateFieldStatement
import Definitions.hex_9c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAdd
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldSize

theorem GlobalTheory.FieldSize.sz_sup : ∀ (F F' : IntermediateField ℚ ℂ) (a b a' b' : ℝ), Sz F a b → Sz F' a' b' → Sz (F ⊔ F') (a + a') (b + b') := by sorry

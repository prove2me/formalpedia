-- Prove2me | Theorems.hex_92.hex_7a.Thm_GlobalTheory_FieldSize_weberSet_finite
-- name    : GlobalTheory.FieldSize.weberSet_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:25.546247+00:00
-- url     : https://prove2.me/theorems/927adf90-16d6-59ca-8547-753a64a2d39a
-- title:
--   Field Size: weber Set finite
-- statement:
--   The Field Size construction uses the weber Set finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberValuesFiniteAlgebraicPermuted.lean#L12-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeberValuesFiniteAlgebraicPermuted.lean#L12-L33

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_9d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvariantIsAlgebraic
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_23.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberValuesFiniteAlgebraicPermuted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize

theorem GlobalTheory.FieldSize.weberSet_finite (L : PeriodPair) {n : ℕ} (hn : 0 < n) : (weberSet L n).Finite := by sorry

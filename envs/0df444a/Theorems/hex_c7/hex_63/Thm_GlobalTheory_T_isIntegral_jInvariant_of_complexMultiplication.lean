-- Prove2me | Theorems.hex_c7.hex_63.Thm_GlobalTheory_T_isIntegral_jInvariant_of_complexMultiplication
-- name    : GlobalTheory.T.isIntegral_jInvariant_of_complexMultiplication
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:41:47.955854+00:00
-- url     : https://prove2.me/theorems/c763b38d-f767-5c85-a9fd-150e7c7198c9
-- title:
--   T: is Integral j Invariant of complex Multiplication
-- statement:
--   The T construction uses the is Integral j Invariant of complex Multiplication property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralJInvariantOfComplexMultiplicationStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralJInvariantOfComplexMultiplicationStatement.lean#L10-L11

import Mathlib
import Definitions.hex_45.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJInvariantOfComplexMultiplication
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_a1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJInvariantOfComplexMultiplicationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIntegral_jInvariant_of_complexMultiplication : ∀ (L : PeriodPair) (c : ℂ) (τ : ℍ) (α : ℂ), IsTauOf L c τ → MulStable L α → α.im ≠ 0 → IsIntegral ℤ (jT τ) := by sorry

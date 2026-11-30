-- Prove2me | Theorems.hex_be.hex_d7.Thm_UpperTheory_module_finite_integralClosure_of_finiteType_perfect
-- name    : UpperTheory.module_finite_integralClosure_of_finiteType_perfect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:25:30.690429+00:00
-- url     : https://prove2.me/theorems/bed7974c-af80-5f56-a2cc-206972216bfa
-- title:
--   Upper Theory: module finite integral Closure of finite Type perfect
-- statement:
--   The Upper Theory construction uses the module finite integral Closure of finite Type perfect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ModuleFiniteIntegralClosureOfFiniteTypePerfect.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ModuleFiniteIntegralClosureOfFiniteTypePerfect.lean#L40-L57

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_58.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteIntegralClosureOfIsIntegrallyClosed
import Definitions.hex_45.hex_45.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ModuleFiniteIntegralClosureOfFiniteTypePerfect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4

theorem UpperTheory.module_finite_integralClosure_of_finiteType_perfect :
    ∀ (k : Type) [Field k] [PerfectField k] (A L : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Field L] [Algebra A L] [Algebra.EssFiniteType A L], Module.Finite A (integralClosure A L) := by sorry

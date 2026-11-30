-- Prove2me | Theorems.hex_ae.hex_eb.Thm_UpperTheory_isFunctionField_of_dedekind_finiteType_fractionRing
-- name    : UpperTheory.isFunctionField_of_dedekind_finiteType_fractionRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:25:42.683973+00:00
-- url     : https://prove2.me/theorems/aeeb74b6-b803-5266-9135-3591640ec507
-- title:
--   Upper Theory: is Function Field of dedekind finite Type fraction Ring
-- statement:
--   The Upper Theory construction uses the is Function Field of dedekind finite Type fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFunctionFieldOfDedekindFiniteTypeFractionRing.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFunctionFieldOfDedekindFiniteTypeFractionRing.lean#L9-L19

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_94.hex_fe.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldFractionRingOfDedekindFiniteType
import Definitions.hex_08.hex_c4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldOfDedekindFiniteTypeFractionRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GroundTheory.FunctionField UpperTheory.Et.Sel LateralTheory.E.E4
open scoped TensorProduct

theorem UpperTheory.isFunctionField_of_dedekind_finiteType_fractionRing :
    ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (B : Subalgebra k K), IsDedekindDomain B → Algebra.FiniteType k B → ¬ IsField B → IsFractionRing B K → IsFunctionField k K := by sorry

-- Prove2me | Theorems.hex_ab.hex_85.Thm_UpperTheory_isFunctionField_fractionRing_of_dedekind_finiteType
-- name    : UpperTheory.isFunctionField_fractionRing_of_dedekind_finiteType
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:36.540269+00:00
-- url     : https://prove2.me/theorems/ab859594-8543-59c1-bbb2-260cc68e6cbd
-- title:
--   Upper Theory: is Function Field fraction Ring of dedekind finite Type
-- statement:
--   The Upper Theory construction uses the is Function Field fraction Ring of dedekind finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFunctionFieldFractionRingOfDedekindFiniteType.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFunctionFieldFractionRingOfDedekindFiniteType.lean#L8-L18

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_e4.hex_9d.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveFunctionField
import Definitions.hex_94.hex_fe.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldFractionRingOfDedekindFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.FunctionField UpperTheory.Et.Sel
open scoped TensorProduct

theorem UpperTheory.isFunctionField_fractionRing_of_dedekind_finiteType :
    ∀ (k B : Type) [Field k] [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B], ¬ IsField B → IsFunctionField k (FractionRing B) := by sorry

-- Prove2me | Theorems.hex_d8.hex_c5.Thm_UpperTheory_exists_subalgebra_eq_range_germToFunctionField
-- name    : UpperTheory.exists_subalgebra_eq_range_germToFunctionField
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:25:25.575431+00:00
-- url     : https://prove2.me/theorems/d8c5039f-3144-594a-8692-c79392c3c159
-- title:
--   Upper Theory: exists subalgebra eq range germ To Function Field
-- statement:
--   The Upper Theory construction uses the exists subalgebra eq range germ To Function Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsSubalgebraEqRangeGermToFunctionField.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsSubalgebraEqRangeGermToFunctionField.lean#L8-L30

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_e2.hex_a1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSubalgebraEqRangeGermToFunctionField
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

theorem UpperTheory.exists_subalgebra_eq_range_germToFunctionField :
    ∀ (k : Type) [Field k] {C : Scheme.{0}} [IsIntegral C] (c : C ⟶ Sp k) [Algebra k C.functionField], Spec.map (CommRingCat.ofHom (algebraMap k C.functionField)) = (C.fromSpecStalk (genericPoint C)) ≫ c → ∀ (W : C.Opens) [Nonempty W], ∃ B : Subalgebra k C.functionField, (B : Set C.functionField) = Set.range (C.germToFunctionField W) := by sorry

-- Prove2me | Theorems.hex_64.hex_01.Thm_UpperTheory_isFunctionField_and_chart_cover_of_isCurve
-- name    : UpperTheory.isFunctionField_and_chart_cover_of_isCurve
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:00.607589+00:00
-- url     : https://prove2.me/theorems/64012f2a-5375-5a76-b98a-fd21d3a02a16
-- title:
--   Upper Theory: is Function Field and chart cover of is Curve
-- statement:
--   The Upper Theory construction uses the is Function Field and chart cover of is Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFunctionFieldAndChartCoverOfIsCurve.lean#L118-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFunctionFieldAndChartCoverOfIsCurve.lean#L118-L141

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_e7.hex_bc.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsCurvePullbackOfIsCurveBaseChange
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsDedekindDomainAffineSectionsOfIsCurve
import Definitions.hex_94.hex_fe.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldFractionRingOfDedekindFiniteType
import Definitions.hex_e2.hex_a1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSubalgebraEqRangeGermToFunctionField
import Definitions.hex_84.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TensorFractionRingExistsMulEqOfDenominator
import Definitions.hex_11.hex_75.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFunctionFieldHomGermOfSurjective
import Definitions.hex_71.hex_a1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SurjectiveOfIsPullbackSpecFieldExt
import Definitions.hex_4e.hex_dd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteNonemptyAffineCoverOfIntegral
import Definitions.hex_47.hex_53.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BaseChangeFunctionFieldHomGenericPointComp
import Definitions.hex_ae.hex_e1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BaseChangeAffineSectionsSubalgebraTensor
import Definitions.hex_08.hex_c4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldOfDedekindFiniteTypeFractionRing
import Definitions.hex_cc.hex_78.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsChartAffineSectionsOfIsCurve
import Definitions.hex_35.hex_34.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldAndChartCoverOfIsCurve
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

theorem UpperTheory.isFunctionField_and_chart_cover_of_isCurve :
    ∀ (k : Type) [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] (c : C ⟶ Sp k), IsCurve c → ∀ [Algebra k C.functionField], Spec.map (CommRingCat.ofHom (algebraMap k C.functionField)) = (C.fromSpecStalk (genericPoint C)) ≫ c → IsFunctionField k C.functionField ∧ ∃ (n : ℕ) (B : Fin n → Subalgebra k C.functionField), (∀ i, IsChart (B i)) ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L], ∃ (X : Scheme.{0}) (_ : IsIntegral X) (u : X ⟶ C) (x : X ⟶ Sp L) (θ : L ⊗[k] C.functionField →+* X.functionField), IsPullback u x c (Spec.map (CommRingCat.ofHom (algebraMap k L))) ∧ (∀ y : X, IsIntegrallyClosed (X.presheaf.stalk y)) ∧ Spec.map (CommRingCat.ofHom (θ.comp Algebra.TensorProduct.includeRight.toRingHom)) ≫ (C.fromSpecStalk (genericPoint C)) = (X.fromSpecStalk (genericPoint X)) ≫ u ∧ Function.Injective θ ∧ (∀ h : X.functionField, ∃ a b, b ≠ 0 ∧ h * θ b = θ a) ∧ ∀ y : X, ∃ (i : Fin n) (m : Ideal (L ⊗[k] B i)), m.IsPrime ∧ ∀ s ∉ m, ∃ w : (X.presheaf.stalk y)ˣ, algebraMap (X.presheaf.stalk y) X.functionField w = θ (inc L (B i) s) := by sorry

-- Prove2me | Theorems.hex_99.hex_b4.Thm_UpperTheory_isChart_affine_sections_of_isCurve
-- name    : UpperTheory.isChart_affine_sections_of_isCurve
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:58.229817+00:00
-- url     : https://prove2.me/theorems/99b444e5-144e-58da-b9cd-fd97b8b1ab61
-- title:
--   Upper Theory: is Chart affine sections of is Curve
-- statement:
--   The Upper Theory construction uses the is Chart affine sections of is Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsChartAffineSectionsOfIsCurve.lean#L40-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsChartAffineSectionsOfIsCurve.lean#L40-L93

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_e7.hex_bc.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsCurvePullbackOfIsCurveBaseChange
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsDedekindDomainAffineSectionsOfIsCurve
import Definitions.hex_ae.hex_e1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BaseChangeAffineSectionsSubalgebraTensor
import Definitions.hex_71.hex_a1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SurjectiveOfIsPullbackSpecFieldExt
import Definitions.hex_cc.hex_78.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsChartAffineSectionsOfIsCurve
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

theorem UpperTheory.isChart_affine_sections_of_isCurve :
    ∀ (k : Type) [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] (c : C ⟶ Sp k), IsCurve c → ∀ [Algebra k C.functionField], Spec.map (CommRingCat.ofHom (algebraMap k C.functionField)) = (C.fromSpecStalk (genericPoint C)) ≫ c → ∀ (W : C.Opens) [Nonempty W], IsAffineOpen W → ∀ B : Subalgebra k C.functionField, (B : Set C.functionField) = Set.range (C.germToFunctionField W) → IsChart B := by sorry

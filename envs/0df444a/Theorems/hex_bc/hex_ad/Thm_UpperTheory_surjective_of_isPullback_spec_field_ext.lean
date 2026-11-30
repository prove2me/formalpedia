-- Prove2me | Theorems.hex_bc.hex_ad.Thm_UpperTheory_surjective_of_isPullback_spec_field_ext
-- name    : UpperTheory.surjective_of_isPullback_spec_field_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:26:56.202516+00:00
-- url     : https://prove2.me/theorems/bcad1991-c170-506d-802d-3cec6e898292
-- title:
--   Upper Theory: surjective of is Pullback spec field ext
-- statement:
--   The Upper Theory construction uses the surjective of is Pullback spec field ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SurjectiveOfIsPullbackSpecFieldExt.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SurjectiveOfIsPullbackSpecFieldExt.lean#L8-L17

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_71.hex_a1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SurjectiveOfIsPullbackSpecFieldExt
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

theorem UpperTheory.surjective_of_isPullback_spec_field_ext :
    ∀ (k L : Type) [Field k] [Field L] [Algebra k L] {C X : Scheme.{0}} (c : C ⟶ Sp k) (u : X ⟶ C) (x : X ⟶ Sp L), IsPullback u x c (Spec.map (CommRingCat.ofHom (algebraMap k L))) → Surjective u := by sorry

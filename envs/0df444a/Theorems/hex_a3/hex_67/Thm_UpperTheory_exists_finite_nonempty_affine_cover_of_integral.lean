-- Prove2me | Theorems.hex_a3.hex_67.Thm_UpperTheory_exists_finite_nonempty_affine_cover_of_integral
-- name    : UpperTheory.exists_finite_nonempty_affine_cover_of_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:25:48.555129+00:00
-- url     : https://prove2.me/theorems/a367bcca-d6f5-51aa-b9f1-f450480901e6
-- title:
--   Upper Theory: exists finite nonempty affine cover of integral
-- statement:
--   The Upper Theory construction uses the exists finite nonempty affine cover of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsFiniteNonemptyAffineCoverOfIntegral.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsFiniteNonemptyAffineCoverOfIntegral.lean#L8-L25

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_4e.hex_dd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteNonemptyAffineCoverOfIntegral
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

theorem UpperTheory.exists_finite_nonempty_affine_cover_of_integral :
    ∀ (C : Scheme.{0}) [CompactSpace C] [IsIntegral C], ∃ (n : ℕ) (U : Fin n → C.Opens), (∀ i, IsAffineOpen (U i)) ∧ (∀ i, Nonempty (U i)) ∧ (0 < n) ∧ ∀ y : C, ∃ i, y ∈ U i := by sorry

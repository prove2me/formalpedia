-- Prove2me | Theorems.hex_8d.hex_b0.Thm_UpperTheory_representable_of_affine
-- name    : UpperTheory.representable_of_affine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T23:51:02.920198+00:00
-- url     : https://prove2.me/theorems/8db0f6c5-be03-5627-9dde-7049880b38b0
-- title:
--   Upper Theory: representable of affine
-- statement:
--   The Upper Theory construction uses the representable of affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RepresentableOfAffine.lean#L6-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RepresentableOfAffine.lean#L6-L70

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_04.hex_6d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EquivOfAffineBijective
import Definitions.hex_00.hex_d6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentableOfAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff

theorem UpperTheory.representable_of_affine :
    LeafHI → B3 → C4 → ∀ (q : ℕ) [NeZero q] (i : ℤ) {P P' : PSh} (r : P' ⟶ P) (c : ∀ T : Scheme.{0}, P'.obj (op T) → Γ(T, ⊤)), (∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (x : P'.obj (op T)), c T' (P'.map f.op x) = f.appTop.hom (c T x)) → (∀ T : Scheme.{0}, Function.Bijective fun x : P'.obj (op T) => (r.app (op T) x, c T x)) → ∀ Y : Scheme.{0}, IsUnit (q : Γ(Y, ⊤)) → ∀ φ : P ⟶ yoneda.obj Y, (∀ T : Scheme.{0}, IsAffine T → Function.Bijective (φ.app (op T))) → Eqv _ (disc.map r) (tw q i) := by sorry

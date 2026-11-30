-- Prove2me | Theorems.hex_80.hex_29.Thm_UpperTheory_vector_bundle_affine_rep
-- name    : UpperTheory.vector_bundle_affine_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:26.532172+00:00
-- url     : https://prove2.me/theorems/8029ef91-602c-504e-a089-504b742c253a
-- title:
--   Upper Theory: vector bundle affine rep
-- statement:
--   The Upper Theory construction uses the vector bundle affine rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/VectorBundleAffineRep.lean#L6-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/VectorBundleAffineRep.lean#L6-L30

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_58.hex_e8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentedByUnits
import Definitions.hex_9c.hex_06.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_VectorBundleAffineRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff

theorem UpperTheory.vector_bundle_affine_rep :
    ∀ (D : Type) [CommRing D] (d : ℕ) (U : (Spec (CommRingCat.of (MvPolynomial (Fin d) D))).Opens), IsCompl' (varIdeal (RingHom.id (MvPolynomial (Fin d) D))) U → ∃ φ : (Vec D d).psh ⟶ yoneda.obj (U : Scheme.{0}), (∀ (T : Scheme.{0}) (x : (Vec D d).obj Γ(T, ⊤)), φ.app (op T) x ≫ U.ι = specOf (ringOf ((Vec.toAff d).app _ x))) ∧ ∀ T : Scheme.{0}, IsAffine T → Function.Bijective (φ.app (op T)) := by sorry

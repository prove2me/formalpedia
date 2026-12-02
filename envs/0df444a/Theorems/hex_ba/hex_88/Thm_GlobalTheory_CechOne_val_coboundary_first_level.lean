-- Prove2me | Theorems.hex_ba.hex_88.Thm_GlobalTheory_CechOne_val_coboundary_first_level
-- name    : GlobalTheory.CechOne.val_coboundary_first_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T14:54:52.460039+00:00
-- url     : https://prove2.me/theorems/ba887ca9-a7bd-5c71-97fd-250329d96a32
-- title:
--   Cech One: val coboundary first level
-- statement:
--   The Cech One construction uses the val coboundary first level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L159-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L159-L182

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CechOne
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.CechOne.val_coboundary_first_level (R : Type) [CommRing R] (F : Shv R) (t : (free R).obj ((cech (fB A B)).obj (op ⦋0⦌)) ⟶ F) :
    val (cobd t) (Spec (CommRingCat.of (B ⊗[A] B))) (P1 A B) =
      ((onRings F).map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom)).hom
        (val t (Spec (CommRingCat.of B)) (P0 A B)) -
      ((onRings F).map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toRingHom)).hom
        (val t (Spec (CommRingCat.of B)) (P0 A B)) := by sorry

-- Prove2me | Theorems.hex_71.hex_86.Thm_GlobalTheory_CechOne_val_cech_map_first_level
-- name    : GlobalTheory.CechOne.val_cech_map_first_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T14:54:40.882173+00:00
-- url     : https://prove2.me/theorems/7186207d-aeb5-5464-97c8-e1cdd5afe3c9
-- title:
--   Cech One: val cech map first level
-- statement:
--   The Cech One construction uses the val cech map first level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L223-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L223-L260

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

theorem GlobalTheory.CechOne.val_cech_map_first_level (R : Type) [CommRing R] (F : Shv R) {B' : Type} [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B')
    (s : (free R).obj ((cech (fB A B)).obj (op ⦋1⦌)) ⟶ F) :
    val ((free R).map ((cechMap (fB A B) (fB A B') _ (spec_algHom φ)).app (op ⦋1⦌)) ≫ s)
        (Spec (CommRingCat.of (B' ⊗[A] B'))) (P1 A B') =
      ((onRings F).map (CommRingCat.ofHom (Algebra.TensorProduct.map φ φ).toRingHom)).hom
        (val s (Spec (CommRingCat.of (B ⊗[A] B))) (P1 A B)) := by sorry

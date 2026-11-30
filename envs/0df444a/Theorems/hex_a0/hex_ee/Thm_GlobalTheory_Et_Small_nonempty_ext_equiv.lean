-- Prove2me | Theorems.hex_a0.hex_ee.Thm_GlobalTheory_Et_Small_nonempty_ext_equiv
-- name    : GlobalTheory.Et.Small.nonempty_ext_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:48:34.587129+00:00
-- url     : https://prove2.me/theorems/a0ee5c30-4322-5fc0-a4ac-9a26738f0f38
-- title:
--   Small: nonempty ext equiv
-- statement:
--   The Small construction uses the nonempty ext equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L66-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L66-L80

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃

theorem GlobalTheory.Et.Small.nonempty_ext_equiv {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w'} B]
    (Φ : A ⥤ B) (h : Good Φ) {Z : A} {Z' : B} (e : ∀ F : A, (Z ⟶ F) ≃ (Z' ⟶ Φ.obj F))
    (he : ∀ {F G : A} (g : Z ⟶ F) (f : F ⟶ G), e G (g ≫ f) = e F g ≫ Φ.map f)
    (n : ℕ) (F : A) (F' : B) (i : Φ.obj F ≅ F') : Nonempty (Ext.{w} Z F n ≃+ Ext.{w'} Z' F' n) := by sorry

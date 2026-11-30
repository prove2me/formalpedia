-- Prove2me | Theorems.hex_a5.hex_01.Thm_P2M_UpperTheory_Cb_ConeDifferentials_pa___d30ebf694df6
-- name    : P2M_UpperTheory_Cb_ConeDifferentials_pa___d30ebf694df6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:46.989237+00:00
-- url     : https://prove2.me/theorems/a501b7b8-8f0f-5827-98dd-b5cc14277076
-- title:
--   P2 M Upper Theory Cb Cone Differentials pa   d30ebf694df6: P2 M Upper Theory Cb Cone Differentials pa   d30ebf694df6
-- statement:
--   The P2 M Upper Theory Cb Cone Differentials pa   d30ebf694df6 construction uses the P2 M Upper Theory Cb Cone Differentials pa   d30ebf694df6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L230-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L230-L232

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W) {R : Type} [CommRing R]
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)

theorem P2M_UpperTheory_Cb_ConeDifferentials_pa___d30ebf694df6 {P : PSh} (a : hoc Z ⟶ disc.obj P) (T : Scheme.{0}ᵒᵖ) (n : ℕ) (s : Sx (hoc Z) (n+1) T) (i : Fin (n+2)) :
    pa Z a T n (((hoc Z).δ i).app T s) = pa Z a T (n+1) s := by sorry

alias «UpperTheory».«Cb».«ConeDifferentials».«pa_δ» := P2M_UpperTheory_Cb_ConeDifferentials_pa___d30ebf694df6

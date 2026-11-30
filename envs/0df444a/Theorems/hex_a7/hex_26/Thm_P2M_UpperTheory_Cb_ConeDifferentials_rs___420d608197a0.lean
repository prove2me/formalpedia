-- Prove2me | Theorems.hex_a7.hex_26.Thm_P2M_UpperTheory_Cb_ConeDifferentials_rs___420d608197a0
-- name    : P2M_UpperTheory_Cb_ConeDifferentials_rs___420d608197a0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:58:57.7163+00:00
-- url     : https://prove2.me/theorems/a7262703-d58b-50db-812f-aa821db9fe6f
-- title:
--   P2 M Upper Theory Cb Cone Differentials rs   420d608197a0: P2 M Upper Theory Cb Cone Differentials rs   420d608197a0
-- statement:
--   The P2 M Upper Theory Cb Cone Differentials rs   420d608197a0 construction uses the P2 M Upper Theory Cb Cone Differentials rs   420d608197a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L111-L113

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
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W)
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)

theorem P2M_UpperTheory_Cb_ConeDifferentials_rs___420d608197a0 {n : ℕ} (s : Sx (hoc Z) (n+1) T) (i : Fin (n+2)) :
    rs Z f (((hoc Z).δ i).app T s) = ((hoc Z).δ i).app W (rs Z f s) := by sorry

alias «UpperTheory».«Cb».«ConeDifferentials».«rs_δ» := P2M_UpperTheory_Cb_ConeDifferentials_rs___420d608197a0

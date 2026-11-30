-- Prove2me | Theorems.hex_62.hex_ff.Thm_UpperTheory_Cb_ConeDifferentials_key_zero
-- name    : UpperTheory.Cb.ConeDifferentials.key_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:41.889131+00:00
-- url     : https://prove2.me/theorems/62ff7abe-87a7-4903-85be-712f96897600
-- title:
--   Cone Differentials: key zero
-- statement:
--   The Cone Differentials construction uses the key zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L155-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L155-L160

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

theorem UpperTheory.Cb.ConeDifferentials.key_zero (R : Type) [CommRing R] (s : Sx (hoc Z) 0 T) (h : Good Z f π e s) :
    (((((chainsP R).obj (hoc Z)).d 1 0).app W).hom (L Z f π e R 0 s)) =
    gen (hoc Z) 0 W (rs Z f s) - gen (hoc Z) 0 W (pt Z (e (π 0 s))) := by sorry

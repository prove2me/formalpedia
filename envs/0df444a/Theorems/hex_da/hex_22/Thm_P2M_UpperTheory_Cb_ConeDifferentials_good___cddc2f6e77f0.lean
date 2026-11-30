-- Prove2me | Theorems.hex_da.hex_22.Thm_P2M_UpperTheory_Cb_ConeDifferentials_good___cddc2f6e77f0
-- name    : P2M_UpperTheory_Cb_ConeDifferentials_good___cddc2f6e77f0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:00.633169+00:00
-- url     : https://prove2.me/theorems/da228e33-a933-5e41-9a53-261d13cc8864
-- title:
--   P2 M Upper Theory Cb Cone Differentials good   cddc2f6e77f0: P2 M Upper Theory Cb Cone Differentials good   cddc2f6e77f0
-- statement:
--   The P2 M Upper Theory Cb Cone Differentials good   cddc2f6e77f0 construction uses the P2 M Upper Theory Cb Cone Differentials good   cddc2f6e77f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L115-L119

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

theorem P2M_UpperTheory_Cb_ConeDifferentials_good___cddc2f6e77f0 (hπ : ∀ n (s : Sx (hoc Z) (n+1) T) i, π n (((hoc Z).δ i).app T s) = π (n+1) s)
    {n : ℕ} {s : Sx (hoc Z) (n+1) T} (h : Good Z f π e s) (i : Fin (n+2)) : Good Z f π e (((hoc Z).δ i).app T s) := by sorry

alias «UpperTheory».«Cb».«ConeDifferentials».«good_δ» := P2M_UpperTheory_Cb_ConeDifferentials_good___cddc2f6e77f0

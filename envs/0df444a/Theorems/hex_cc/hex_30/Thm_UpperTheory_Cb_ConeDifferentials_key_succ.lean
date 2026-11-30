-- Prove2me | Theorems.hex_cc.hex_30.Thm_UpperTheory_Cb_ConeDifferentials_key_succ
-- name    : UpperTheory.Cb.ConeDifferentials.key_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:48.010019+00:00
-- url     : https://prove2.me/theorems/cc304135-547f-5d19-8b50-937c66955fcb
-- title:
--   Cone Differentials: key succ
-- statement:
--   The Cone Differentials construction uses the key succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L137-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L137-L153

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

theorem UpperTheory.Cb.ConeDifferentials.key_succ (R : Type) [CommRing R]
    (hπ : ∀ n (s : Sx (hoc Z) (n+1) T) i, π n (((hoc Z).δ i).app T s) = π (n+1) s)
    {n : ℕ} (s : Sx (hoc Z) (n+1) T) (h : Good Z f π e s) :
    (((((chainsP R).obj (hoc Z)).d (n+2) (n+1)).app W).hom (L Z f π e R (n+1) s)) +
      Lh Z f π e R n (((((chainsP R).obj (hoc Z)).d (n+1) n).app T).hom (gen (hoc Z) (n+1) T s)) =
    gen (hoc Z) (n+1) W (rs Z f s) := by sorry

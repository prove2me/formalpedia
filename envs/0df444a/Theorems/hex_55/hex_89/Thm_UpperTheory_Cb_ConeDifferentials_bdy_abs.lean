-- Prove2me | Theorems.hex_55.hex_89.Thm_UpperTheory_Cb_ConeDifferentials_bdy_abs
-- name    : UpperTheory.Cb.ConeDifferentials.bdy_abs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:43.109277+00:00
-- url     : https://prove2.me/theorems/55891eea-d74b-5099-954a-3d83a68c0ff2
-- title:
--   Cone Differentials: bdy abs
-- statement:
--   The Cone Differentials construction uses the bdy abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L234-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L234-L256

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

theorem UpperTheory.Cb.ConeDifferentials.bdy_abs {P : PSh} (a : hoc Z ⟶ disc.obj P) (e : P.obj T → (Z.flip.obj W).Elements)
    {n : ℕ} (z : (((chainsP R).obj (hoc Z)).X n).obj T) (hc : Cyc _ n T z)
    (hb : Bdy _ n T ((((chainsP R).map a).f n).app T |>.hom z))
    (hz : Sup (hoc Z) n T z {s | Good Z f (pa Z a T) e s}) :
    Bdy ((chainsP R).obj (hoc Z)) n W (((((chainsP R).obj (hoc Z)).X n).map f).hom z) := by sorry

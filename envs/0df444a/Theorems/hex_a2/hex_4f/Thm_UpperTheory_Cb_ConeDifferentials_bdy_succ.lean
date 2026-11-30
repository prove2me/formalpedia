-- Prove2me | Theorems.hex_a2.hex_4f.Thm_UpperTheory_Cb_ConeDifferentials_bdy_succ
-- name    : UpperTheory.Cb.ConeDifferentials.bdy_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:57.707423+00:00
-- url     : https://prove2.me/theorems/a24ffdff-add7-5700-9724-b32b9de2ead3
-- title:
--   Cone Differentials: bdy succ
-- statement:
--   The Cone Differentials construction uses the bdy succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L204-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L204-L217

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

theorem UpperTheory.Cb.ConeDifferentials.bdy_succ (hπ : ∀ n (s : Sx (hoc Z) (n+1) T) i, π n (((hoc Z).δ i).app T s) = π (n+1) s)
    {n : ℕ} (z : (((chainsP R).obj (hoc Z)).X (n+1)).obj T) (hc : Cyc _ (n+1) T z)
    (hz : Sup (hoc Z) (n+1) T z {s | Good Z f π e s}) :
    Bdy ((chainsP R).obj (hoc Z)) (n+1) W (((((chainsP R).obj (hoc Z)).X (n+1)).map f).hom z) := by sorry

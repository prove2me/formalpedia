-- Prove2me | Theorems.hex_55.hex_99.Thm_GlobalTheory_AbDual_evc_eq
-- name    : GlobalTheory.AbDual.evc_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:30:09.890807+00:00
-- url     : https://prove2.me/theorems/5599a575-0895-582e-8115-b8c5c08c4087
-- title:
--   Ab Dual: evc eq
-- statement:
--   The Ab Dual construction uses the evc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean#L135-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean#L135-L141

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S S' : Scheme.{0}} {b : S' ⟶ S}
variable {A B : Over S} [GrpObj A] [GrpObj B] {A' B' : Over S'} [GrpObj A'] [GrpObj B']
  {f : A'.left ⟶ A.left} {g : B'.left ⟶ B.left} {h : (A' ⊗ B').left ⟶ (A ⊗ B).left}

theorem GlobalTheory.AbDual.evc_eq (h₁ : h ≫ (fst A B).left = (fst A' B').left ≫ f)
    (h₂ : h ≫ (snd A B).left = (snd A' B').left ≫ g) {P : LB (A ⊗ B).left} {P' : LB (A' ⊗ B').left}
    (hP : P.IsLB) (hP' : P'.IsLB) (e : LBIso (P.pull h) P') {X : Scheme.{0}} {s : X ⟶ S'} {s₀ : X ⟶ S}
    (a : Over.mk s ⟶ A') (t : Over.mk s ⟶ B') (a₀ : Over.mk s₀ ⟶ A) (t₀ : Over.mk s₀ ⟶ B)
    (ha : a.left ≫ f = a₀.left) (ht : t.left ≫ g = t₀.left) : evc hP' a t = evc hP a₀ t₀ := by sorry

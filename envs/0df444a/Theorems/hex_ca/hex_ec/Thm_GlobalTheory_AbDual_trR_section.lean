-- Prove2me | Theorems.hex_ca.hex_ec.Thm_GlobalTheory_AbDual_trR_section
-- name    : GlobalTheory.AbDual.trR_section
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:39:40.3633+00:00
-- url     : https://prove2.me/theorems/caecf5aa-6c87-44a4-b83c-7fd25aaa2c0a
-- title:
--   Ab Dual: tr R section
-- statement:
--   The Ab Dual construction uses the tr R section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean#L184-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean#L184-L197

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

theorem GlobalTheory.AbDual.trR_section (hf : IsGrpPullback A' A b f) (T : Over S') :
    (lift (pushP hf (s := (A' ⊗ T).hom) rfl (fst A' T))
      (Over.homMk (snd A' T).left (by show _ ≫ T.hom ≫ b = _ ≫ b; rw [← Category.assoc, Over.w (snd A' T)]) :
        Over.mk ((A' ⊗ T).hom ≫ b) ⟶ Over.mk (T.hom ≫ b))).left ≫ (trR hf T).left = 𝟙 _ := by sorry

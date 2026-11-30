-- Prove2me | Theorems.hex_cf.hex_4a.Thm_GlobalTheory_AbDual_left_ext
-- name    : GlobalTheory.AbDual.left_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:29:43.675117+00:00
-- url     : https://prove2.me/theorems/cf4a9bb2-3e4d-56fd-af28-12cdff71474b
-- title:
--   Ab Dual: left ext
-- statement:
--   The Ab Dual construction uses the left ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean#L17-L23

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

theorem GlobalTheory.AbDual.left_ext {P Q : Over S} {X : Scheme.{0}} {u v : X ⟶ (P ⊗ Q).left}
    (h₁ : u ≫ (fst P Q).left = v ≫ (fst P Q).left) (h₂ : u ≫ (snd P Q).left = v ≫ (snd P Q).left) : u = v := by sorry

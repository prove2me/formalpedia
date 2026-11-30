-- Prove2me | Theorems.hex_88.hex_bf.Thm_GlobalTheory_AbDual_liftPt_left
-- name    : GlobalTheory.AbDual.liftPt_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:37:47.986864+00:00
-- url     : https://prove2.me/theorems/88bf4ba4-0059-44e5-9362-7d5662be79c3
-- title:
--   Ab Dual: lift Pt left
-- statement:
--   The Ab Dual construction uses the lift Pt left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean#L37-L39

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
variable {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G'] {φ : G'.left ⟶ G.left}

theorem GlobalTheory.AbDual.liftPt_left (hφ : IsGrpPullback G' G b φ) {X : Scheme.{0}} (s : X ⟶ S') (x : X ⟶ G.left)
    (w : x ≫ G.hom = s ≫ b) : (liftPt hφ s x w).left ≫ φ = x := by sorry

-- Prove2me | Theorems.hex_d5.hex_2e.Thm_GlobalTheory_EndLoc_ActUnr_lift_left_comp_sqMap
-- name    : GlobalTheory.EndLoc.ActUnr.lift_left_comp_sqMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:35:23.114828+00:00
-- url     : https://prove2.me/theorems/d52eff61-ff3f-4010-ad80-c86b1fd2ef5b
-- title:
--   Act Unr: lift left comp sq Map
-- statement:
--   The Act Unr construction uses the lift left comp sq Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormallyUnramifiedAdjointRingActionScheme.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormallyUnramifiedAdjointRingActionScheme.lean#L78-L85

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_56.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfPullbackQuotientEq
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedAdjointRingActionScheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.EndLoc GlobalTheory.EndLoc.ActUnr
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {G : Over S} {B : Over S'} {φ : B.left ⟶ G.left}

theorem GlobalTheory.EndLoc.ActUnr.lift_left_comp_sqMap (w : φ ≫ G.hom = B.hom ≫ f) (x' y' : B ⊗ B ⟶ B) (x y : G ⊗ G ⟶ G)
    (hx : x'.left ≫ φ = sqMap w ≫ x.left) (hy : y'.left ≫ φ = sqMap w ≫ y.left) :
    (lift x' y').left ≫ sqMap w = sqMap w ≫ (lift x y).left := by sorry

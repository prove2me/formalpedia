-- Prove2me | Theorems.hex_c9.hex_51.Thm_GlobalTheory_EndLoc_HomGlue_homProj_app
-- name    : GlobalTheory.EndLoc.HomGlue.homProj_app
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:59:36.589935+00:00
-- url     : https://prove2.me/theorems/c951bc38-3928-4d4f-8b3a-08db98357f47
-- title:
--   Hom Glue: hom Proj app
-- statement:
--   The Hom Glue construction uses the hom Proj app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OfGroupPullbackDataBase.lean#L152-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OfGroupPullbackDataBase.lean#L152-L153

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_18.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsRepresentableOfCover
import Definitions.hex_c4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfGroupPullbackDataBase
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc GlobalTheory.EndLoc.HomGlue
variable {S : Scheme.{0}} (A B : Over S) [GrpObj A] [GrpObj B] (L : LB A.left) (M : LB B.left)
variable {A B L M}

theorem GlobalTheory.EndLoc.HomGlue.homProj_app (hL : L.IsLB) (hM : M.IsLB) {Z : Scheme.{0}} (x : Pt A B L M Z) :
    (homProj A B L M hL hM).app (Opposite.op Z) x = x.t := by sorry

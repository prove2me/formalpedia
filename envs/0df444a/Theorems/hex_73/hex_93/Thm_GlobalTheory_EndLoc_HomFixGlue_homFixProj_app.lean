-- Prove2me | Theorems.hex_73.hex_93.Thm_GlobalTheory_EndLoc_HomFixGlue_homFixProj_app
-- name    : GlobalTheory.EndLoc.HomFixGlue.homFixProj_app
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:57:44.087791+00:00
-- url     : https://prove2.me/theorems/7393b717-4da8-49e3-8c77-24cf20a0c985
-- title:
--   Hom Fix Glue: hom Fix Proj app
-- statement:
--   The Hom Fix Glue construction uses the hom Fix Proj app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomFixFunctorMapVal.lean#L123-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomFixFunctorMapVal.lean#L123-L124

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_18.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsRepresentableOfCover
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_be.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixFunctorMapVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc GlobalTheory.EndLoc.HomFixGlue

theorem GlobalTheory.EndLoc.HomFixGlue.homFixProj_app {S : Scheme.{0}} (A B : Over S) [GrpObj A] [GrpObj B] (L : LB A.left) (M : LB B.left)
    {T : Scheme.{0}ᵒᵖ} (p : (homFixFunctor A B L M).obj T) : (homFixProj A B L M).app T p = p.1.1 := by sorry

attribute [defeq] GlobalTheory.EndLoc.HomFixGlue.homFixProj_app

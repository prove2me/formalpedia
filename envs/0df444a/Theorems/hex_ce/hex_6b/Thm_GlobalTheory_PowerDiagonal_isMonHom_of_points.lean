-- Prove2me | Theorems.hex_ce.hex_6b.Thm_GlobalTheory_PowerDiagonal_isMonHom_of_points
-- name    : GlobalTheory.PowerDiagonal.isMonHom_of_points
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:34:09.773484+00:00
-- url     : https://prove2.me/theorems/ce6b4018-09f8-520b-acee-8ac63651c8f6
-- title:
--   Power Diagonal: is Mon Hom of points
-- statement:
--   The Power Diagonal construction uses the is Mon Hom of points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerIsoDiagonalOfLPowerTorsionAction.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerIsoDiagonalOfLPowerTorsionAction.lean#L19-L27

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_44.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerIsoDiagonalOfLPowerTorsionAction
import Theorems.hex_04.hex_e7.Thm_GlobalTheory_GroupGlue_isMonHom_of_points
import Theorems.hex_34.hex_2d.Thm_GlobalTheory_TorusQuotLift_isMonHom_of_points

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowerDiagonal
variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

theorem GlobalTheory.PowerDiagonal.isMonHom_of_points {X Y : C} [MonObj X] [MonObj Y] (f : X ⟶ Y)
    (h1 : ∀ T : C, (1 : T ⟶ X) ≫ f = 1)
    (hm : ∀ (T : C) (x y : T ⟶ X), (x * y) ≫ f = (x ≫ f) * (y ≫ f)) : IsMonHom f := by sorry

-- Prove2me | Theorems.hex_8b.hex_d6.Thm_GlobalTheory_GSep_ConstTerm_sub_mem_of_sumI
-- name    : GlobalTheory.GSep.ConstTerm.sub_mem_of_sumI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T03:22:38.918086+00:00
-- url     : https://prove2.me/theorems/8bd60803-df28-5b27-87d0-f9dda34594a0
-- title:
--   Const Term: sub mem of sum I
-- statement:
--   The Const Term construction uses the sub mem of sum I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberIndexZeroTermEqThetaRatioMod.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberIndexZeroTermEqThetaRatioMod.lean#L20-L31

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_be.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotTwistSumZeroFamily
import Definitions.hex_43.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMemberPOfIsMember
import Definitions.hex_08.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumIOfSumFMul
import Definitions.hex_a2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTermNonzeroIndexMemMaximalIdealStatement
import Definitions.hex_5f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberIndexZeroTermEqThetaRatioMod
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.ConstTerm

theorem GlobalTheory.GSep.ConstTerm.sub_mem_of_sumI {V Ix : Type} [CommRing V] {I : Ideal V} {y : Ix → V} {v : V} (h : SumI I y v) (i₀ : Ix)
    (hy : ∀ j, j ≠ i₀ → y j ∈ I) : v - y i₀ ∈ I := by sorry

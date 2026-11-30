-- Prove2me | Theorems.hex_63.hex_21.Thm_P2M_GlobalTheory_GtDict_fn__ne_zero_4097970ddfe1
-- name    : P2M_GlobalTheory_GtDict_fn__ne_zero_4097970ddfe1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:56:24.670192+00:00
-- url     : https://prove2.me/theorems/6321c1cc-770c-4918-a59b-563ba8276cb9
-- title:
--   P2 M Global Theory Gt Dict fn  ne zero 4097970ddfe1: P2 M Global Theory Gt Dict fn  ne zero 4097970ddfe1
-- statement:
--   The P2 M Global Theory Gt Dict fn  ne zero 4097970ddfe1 construction uses the P2 M Global Theory Gt Dict fn  ne zero 4097970ddfe1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/ExistsChartComplexPoint.lean#L291-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/ExistsChartComplexPoint.lean#L291-L299

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_85.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ZeroFLeftExt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
open GlobalTheory.GtDict
variable {D₀ : Out.DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)

theorem P2M_GlobalTheory_GtDict_fn__ne_zero_4097970ddfe1 {th : D₀.P.L.Sec} (h : ∃ j, th.f j ≠ 0) : d.fn₁ th ≠ 0 := by sorry

alias «GlobalTheory».«GtDict».«fn₁_ne_zero» := P2M_GlobalTheory_GtDict_fn__ne_zero_4097970ddfe1

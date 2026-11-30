-- Prove2me | Theorems.hex_8a.hex_42.Thm_P2M_GlobalTheory_GtDict_ex_comp_fam_B_9536d71fdcb9
-- name    : P2M_GlobalTheory_GtDict_ex_comp_fam_B_9536d71fdcb9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:39:48.003799+00:00
-- url     : https://prove2.me/theorems/8a42ed10-59f2-5555-888b-0032f5c510d7
-- title:
--   P2 M Global Theory Gt Dict ex comp fam B 9536d71fdcb9: P2 M Global Theory Gt Dict ex comp fam B 9536d71fdcb9
-- statement:
--   The P2 M Global Theory Gt Dict ex comp fam B 9536d71fdcb9 construction uses the P2 M Global Theory Gt Dict ex comp fam B 9536d71fdcb9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/ExistsChartComplexPoint.lean#L120-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/ExistsChartComplexPoint.lean#L120-L131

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

theorem P2M_GlobalTheory_GtDict_ex_comp_fam_B_9536d71fdcb9 (z : Fin d.A.gB → ℂ) (α : d.A.X) (k : Fin 4) :
    (d.u.ex z).left ≫ D₀.famφB (d.eX α) k = (d.u.ex (![z, z + d.A.ct α, d.A.ct α, 0] k)).left := by sorry

alias «GlobalTheory».«GtDict».«ex_comp_famφB» := P2M_GlobalTheory_GtDict_ex_comp_fam_B_9536d71fdcb9

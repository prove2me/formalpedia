-- Prove2me | Theorems.hex_bd.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Rec_ReadEx_lin_core
-- name    : GlobalTheory.CompanionTheory.Ar.Rec.ReadEx.lin_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:53:27.743573+00:00
-- url     : https://prove2.me/theorems/bdbf770a-7a2d-5bcd-9377-b0939865c6d2
-- title:
--   Read Ex: lin core
-- statement:
--   The Read Ex construction uses the lin core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerComponentsCompatibleLaws.lean#L214-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerComponentsCompatibleLaws.lean#L214-L257

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CInfGood
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
import Definitions.hex_ef.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_FlatChernWeightEqOfIndependence
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_42.hex_25.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_RegularFormsIsBundleProjectiveCover
import Definitions.hex_17.hex_e9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwistedDualRegularFormsFiniteCover
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_c4.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AdelicGLLastRowAndDetModuleUnderLeftMultiplicati
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_0e.hex_a7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_SmallOnTower
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_0a.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_c2.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameStatement
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_9a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonemptyCptOverOfFlatPreimmersion
import Definitions.hex_52.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompComparisonMiddle
import Definitions.hex_85.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagEqualChangeLowerTriangular
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameLawsOfModuli
import Definitions.hex_40.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularInvOfDiagNe
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_14.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericLuDecompositionUniqueStatement
import Definitions.hex_24.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LuFactorsGenerateSameFieldStatement
import Definitions.hex_fe.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgIndepOfSameAdjoinStatement
import Definitions.hex_b3.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagTriangularChangeStatement
import Definitions.hex_27.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointBorelSectionScalingStatement
import Definitions.hex_15.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginComponentGenericPointStatement
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombBaseChangeStatement
import Definitions.hex_77.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerComponentsCompatibleLaws
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.ReadEx

theorem GlobalTheory.CompanionTheory.Ar.Rec.ReadEx.lin_core {Ω₀ Ω Li₀ Li : Type} [Field Ω₀] [Field Ω] [Algebra Ω₀ Ω] [AddCommGroup Li₀] [Module Ω₀ Li₀]
    [AddCommGroup Li] [Module Ω Li] (j : Li₀ →+ Li) {S : Type} [Finite S] {r : S → ℕ}
    (V₀ : S → Submodule Ω₀ Li₀) (b : ∀ s, Fin (r s) → Li) (d : ℕ) (hg : IsGenericFlag (Ω' := Ω) j V₀ b d)
    (ec : ∀ s, Fin (r s) → Li₀) (hec : ∀ s, LinearIndependent Ω₀ (ec s)) (hmem : ∀ s k, ec s k ∈ V₀ s)
    (hf : ∀ s, LinearIndependent Ω fun k => j (ec s k)) :
    ∃ v Tm : ∀ s, Matrix (Fin (r s)) (Fin (r s)) Ω, (∀ s k, v s k k = 1) ∧ (∀ s l k, l < k → v s l k = 0) ∧
      AlgebraicIndependent Ω₀ (fun q : Σ s, {lk : Fin (r s) × Fin (r s) // lk.2 < lk.1} => v q.1 q.2.1.1 q.2.1.2) ∧
      Module.finrank (IntermediateField.adjoin Ω₀
        (Set.range fun q : Σ s, Fin (r s) × Fin (r s) => v q.1 q.2.1 q.2.2)) Ω = d ∧
      (∀ s i, b s i = ∑ m, Tm s i m • ∑ l, v s l m • j (ec s l)) ∧ (∀ s i m, i < m → Tm s i m = 0) ∧
      ∀ s i, Tm s i i ≠ 0 := by sorry

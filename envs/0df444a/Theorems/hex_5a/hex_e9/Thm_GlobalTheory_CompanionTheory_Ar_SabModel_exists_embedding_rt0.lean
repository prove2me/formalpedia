-- Prove2me | Theorems.hex_5a.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_SabModel_exists_embedding_rt0
-- name    : GlobalTheory.CompanionTheory.Ar.SabModel.exists_embedding_rt0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:07:45.096345+00:00
-- url     : https://prove2.me/theorems/5ae9f8d8-8254-554d-9d32-2a839a45543e
-- title:
--   Sab Model: exists embedding rt0
-- statement:
--   The Sab Model construction uses the exists embedding rt0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieSignatureNumberField.lean#L115-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieSignatureNumberField.lean#L115-L138

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_3a.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LevClauses
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniquePoint
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_82.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemePointObject
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ModuliNonemptyOfObj
import Definitions.hex_c1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPrincipalDim
import Definitions.hex_41.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TateIsoDatumExistsStatement
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NumberFieldPointIntegralLiftStatement
import Definitions.hex_69.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalGoodReductionExtendsStatement
import Definitions.hex_b4.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointsNumberFieldStatement
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalLieMultiplicityTypeStatement
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_fd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullTorsionIsometryOfTateIsoQ
import Definitions.hex_28.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieSignatureNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SabModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.SabModel.exists_embedding_rt0 {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) {L : Type} [Field L]
    [NumberField L] (ρ : L) (hρ : ρ ^ 2 = -(H.d : L)) : ∃ σ : L →+* ℂ, σ ρ = H.rt0 := by sorry

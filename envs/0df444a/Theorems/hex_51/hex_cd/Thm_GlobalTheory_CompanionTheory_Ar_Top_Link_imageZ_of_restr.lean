-- Prove2me | Theorems.hex_51.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Top_Link_imageZ_of_restr
-- name    : GlobalTheory.CompanionTheory.Ar.Top.Link.imageZ_of_restr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:40:15.725065+00:00
-- url     : https://prove2.me/theorems/51cd2562-6257-5c01-a99e-6af0e21ef6f9
-- title:
--   Link: image Z of restr
-- statement:
--   The Link construction uses the image Z of restr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GoodTowerGlobalConditions.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GoodTowerGlobalConditions.lean#L55-L62

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBound
import Definitions.hex_c4.hex_d4.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagOnHodge
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_b4.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusLabelsShapeStatement
import Definitions.hex_68.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompRootModelPrimesStatement
import Definitions.hex_ae.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelBlockPullbackStatement
import Definitions.hex_3f.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIsometricHermLineStatement
import Definitions.hex_14.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerConvI2Statement
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBirationalArithVarStatement
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ImageCptReflOfGenPt
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_0f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline
import Definitions.hex_96.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginComparisonSubsetStatement
import Definitions.hex_9c.hex_78.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightBoundOfArithVarStatement
import Definitions.hex_69.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginHeightComparisonThreeStatement
import Definitions.hex_07.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginHeightComparisonTwoStatement
import Definitions.hex_a8.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoEqRelinedIsometricVertStatement
import Definitions.hex_9f.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerGlobalConditions
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree (ComponentData ComponentSetting degMu ArLimExists slX)
open MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open GlobalTheory.CompanionTheory.Ar.Num
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.Link

theorem GlobalTheory.CompanionTheory.Ar.Top.Link.imageZ_of_restr {K₀ K : Type} [Fintype K₀] [Fintype K] {J₀ : K₀ → Type} {J : K → Type} [∀ k, Fintype (J₀ k)]
    [∀ k, Fintype (J k)] {Ω₀ Ω : Type} [Field Ω₀] [Field Ω] (i : Ω₀ →+* Ω) (y₀ : (Σ k, J₀ k) → Ω₀) (y : (Σ k, J k) → Ω)
    {κ : K₀ → K} {v : (Σ k, J₀ k) → Σ k, J k} (hv : IsBlockMap κ v) (hy : ∀ p, y (v p) = i (y₀ p)) :
    imageZ v (mCoordIdeal y) = mCoordIdeal y₀ := by sorry

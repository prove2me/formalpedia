-- Prove2me | Theorems.hex_83.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_noeth_good
-- name    : GlobalTheory.CompanionTheory.Ar.TorusUnif.noeth_good
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:08:13.764968+00:00
-- url     : https://prove2.me/theorems/8354be5e-f7f6-59ec-be40-16740a696898
-- title:
--   Torus Unif: noeth good
-- statement:
--   The Torus Unif construction uses the noeth good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SemiabelianLieMetricHeight.lean#L27-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SemiabelianLieMetricHeight.lean#L27-L82

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_00.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelValueLift
import Definitions.hex_09.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactSphere
import Definitions.hex_38.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianFiniteCoverTorusStatement
import Definitions.hex_18.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusInjectiveOnOpenStatement
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_7f.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsFiniteTypeOverIntegersStatement
import Definitions.hex_d2.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AnalyticPointsFiniteCompactStatement
import Definitions.hex_18.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricFinitePullbackStatement
import Definitions.hex_24.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricTorusPullbackStatement
import Definitions.hex_f8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteSurjectiveLiftsPointsStatement
import Definitions.hex_94.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IrreducibleClosedIntegralSubschemeStatement
import Definitions.hex_84.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusSplitPullbackGenericStatement
import Definitions.hex_1e.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianSquareNormGramStatement
import Definitions.hex_e3.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianLieMetricHeight
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusUnif

theorem GlobalTheory.CompanionTheory.Ar.TorusUnif.noeth_good {T : Type} [TopologicalSpace T] [TopologicalSpace.NoetherianSpace T] (Good : ℝ → T → Prop)
    (mono : ∀ C C' t, C ≤ C' → Good C t → Good C' t)
    (step : ∀ F : Set T, IsClosed F → IsIrreducible F → ∃ F' : Set T, IsClosed F' ∧ F' ⊂ F ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ F, t ∉ F' → Good C t) : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, Good C t := by sorry

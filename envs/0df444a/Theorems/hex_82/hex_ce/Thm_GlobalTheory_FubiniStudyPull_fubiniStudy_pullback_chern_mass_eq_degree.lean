-- Prove2me | Theorems.hex_82.hex_ce.Thm_GlobalTheory_FubiniStudyPull_fubiniStudy_pullback_chern_mass_eq_degree
-- name    : GlobalTheory.FubiniStudyPull.fubiniStudy_pullback_chern_mass_eq_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:41:05.207164+00:00
-- url     : https://prove2.me/theorems/82ce15dc-8a7a-500d-a536-aa6c36141384
-- title:
--   Fubini Study Pull: fubini Study pullback chern mass eq degree
-- statement:
--   The Fubini Study Pull construction uses the fubini Study pullback chern mass eq degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FubiniStudyPullbackChernMassEqDegree.lean#L26-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FubiniStudyPullbackChernMassEqDegree.lean#L26-L54

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreePullbackFormula
import Definitions.hex_5e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntPullFubiniStudyEqZeroOfNotDominantStatement
import Definitions.hex_36.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormFubiniStudyTotalStatement
import Definitions.hex_44.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopSelfIntersectionPullbackEqDegreeMulStatement
import Definitions.hex_f9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopSelfIntersectionPullbackEqZeroOfNotDominantStatement
import Definitions.hex_84.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassPullMulDegreeFieldStatement
import Definitions.hex_21.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSpaceIntegralSmoothProjectiveDimStatement
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeGenericPointNeZeroProjectiveSameDimStatement
import Definitions.hex_a2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopSelfIntersectionO1ProjectiveStatement
import Definitions.hex_df.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyPullbackChernMassEqDegree
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FubiniStudyPull

theorem GlobalTheory.FubiniStudyPull.fubiniStudy_pullback_chern_mass_eq_degree : ∀ (Y : Var ℂ) (π : Y.X ⟶ PSpace ℂ Y.dim)
    (hπ : π ≫ PSpace.str ℂ Y.dim = Y.str),
    Weight.chernInt (((ProjSpace.hermitianTwistingSheaf ℂ Y.dim).φ (RingHom.id ℂ)).pull π hπ) Y.dim Set.univ
      (fun _ => 1) = (topSelfIntersection ℂ ((ProjSpace.O1 ℂ Y.dim).pull π) Y.dim : ℝ) := by sorry

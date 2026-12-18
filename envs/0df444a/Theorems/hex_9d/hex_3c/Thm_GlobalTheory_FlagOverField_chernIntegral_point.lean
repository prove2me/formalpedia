-- Prove2me | Theorems.hex_9d.hex_3c.Thm_GlobalTheory_FlagOverField_chernIntegral_point
-- name    : GlobalTheory.FlagOverField.chernIntegral_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:02:05.973089+00:00
-- url     : https://prove2.me/theorems/9d3cec84-be6f-5951-b5d6-3d8e70182728
-- title:
--   Flag Over Field: chern Integral point
-- statement:
--   The Flag Over Field construction uses the chern Integral point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleMetricSetup.lean#L40-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleMetricSetup.lean#L40-L77

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_52.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernDegreePoint_f11e9be2d82b1ae3
import Definitions.hex_2a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmoothHermitianMetricProjectiveVariety
import Definitions.hex_0c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormExists
import Definitions.hex_16.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectionSurjective
import Definitions.hex_33.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectiveOverBase
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimSmoothSurjectiveTotal
import Definitions.hex_eb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleExistsAfterBaseChange
import Definitions.hex_3f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodMetricChernIntegralEval
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_0a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSmoothRelativeDimensionStatement
import Definitions.hex_e1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyGenericFibreStatement
import Definitions.hex_90.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalAdaptedFrameMatrixStatement
import Definitions.hex_8a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameParahoricTransitionStatement
import Definitions.hex_7f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParahoricActionPreservesAdaptedFrameStatement
import Definitions.hex_75.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameBaseChangeFieldPointStatement
import Definitions.hex_0f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootDivisorsOfFrameBundleStatement
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyEmbedsComplexStatement
import Definitions.hex_1c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleGeometricallyConnectedStatement
import Definitions.hex_17.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleMetricSetup
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_ab.hex_1d.Thm_GlobalTheory_GoodMetric_PointChern_chernIntegral_point
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CovTop GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory GlobalTheory.FlagOverField
open MeasureTheory GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)

theorem GlobalTheory.FlagOverField.chernIntegral_point {F : Type} [Field F] (σ : F →+* ℂ) {ι : Type} [Fintype ι] {m : ι → ℕ} (X : GlobalTheory.ProjVar.Var F)
    (E : GlobalTheory.FlagBundle.Fr (GlobalTheory.FlagBundle.ratOf X) m 0) (hX : X.dim = 0) :
    ∃ H : GlobalTheory.FlagBundle.Mat m X.Fn → CxPts X.str σ → GlobalTheory.FlagBundle.Mat m ℂ,
      IsMetricOn E ⊤ H ∧ IsGood E ⊤ H ∧ ∀ (R : MvPolynomial (ι × ℕ) ℝ) (t : ℝ), HasChernIntegral E ⊤ H R t →
        t = MvPolynomial.eval (fun x : ι × ℕ => if x.2 = 0 then (1 : ℝ) else 0) R := by sorry

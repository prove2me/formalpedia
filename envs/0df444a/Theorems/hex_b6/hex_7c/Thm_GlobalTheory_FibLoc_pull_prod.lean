-- Prove2me | Theorems.hex_b6.hex_7c.Thm_GlobalTheory_FibLoc_pull_prod
-- name    : GlobalTheory.FibLoc.pull_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:34:08.301996+00:00
-- url     : https://prove2.me/theorems/b67cb948-2989-522f-aff6-3dc3a94cb707
-- title:
--   Fib Loc: pull prod
-- statement:
--   The Fib Loc construction uses the pull prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleLineBundleChernRelation.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleLineBundleChernRelation.lean#L37-L41

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_cf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FsOne
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableProdPt
import Definitions.hex_59.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellChart
import Definitions.hex_51.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtalePolynomialSubstitution
import Definitions.hex_fc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleAffinePolynomialCoordsStatement
import Definitions.hex_62.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernRealClosedStatement
import Definitions.hex_c6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsMapHolomorphicStatement
import Definitions.hex_11.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPullbackStatement
import Definitions.hex_aa.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormOneAddMulSmulStatement
import Definitions.hex_bd.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasPullbackEqChartExpression
import Definitions.hex_07.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormPullbackHolomorphicStatement
import Definitions.hex_f8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityPullbackEqNormSqDetMul
import Definitions.hex_a7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDensityPushforwardIntegral
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCellFrameOfSpans
import Definitions.hex_73.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLinePullbackForm
import Definitions.hex_48.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprEqZeroOfCardNe
import Definitions.hex_ea.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleLineBundleChernRelation
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_d5.hex_f0.Thm_GlobalTheory_FlagLocal_Same_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open GlobalTheory.Points
open scoped Classical ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FibLoc
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.FibTriv (prodPt basePt)
open scoped ENNReal ComplexConjugate

theorem GlobalTheory.FibLoc.pull_prod {n m : ℕ} (L : V n →L[ℂ] V m) {ι : Type} (s : Finset ι) (f : ι → Ev m) (g : ι → Ev n)
    (h : ∀ a, pull L (f a : Alt m) = g a) : pull L ((∏ a ∈ s, f a : Ev m) : Alt m) = (∏ a ∈ s, g a : Ev n) := by sorry

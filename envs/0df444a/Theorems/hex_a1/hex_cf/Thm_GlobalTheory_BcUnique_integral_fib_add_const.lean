-- Prove2me | Theorems.hex_a1.hex_cf.Thm_GlobalTheory_BcUnique_integral_fib_add_const
-- name    : GlobalTheory.BcUnique.integral_fib_add_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:02:04.977425+00:00
-- url     : https://prove2.me/theorems/a1cfbad6-425d-544c-99f5-954a65171e72
-- title:
--   Bc Unique: integral fib add const
-- statement:
--   The Bc Unique construction uses the integral fib add const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegralConstantFamily.lean#L206-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegralConstantFamily.lean#L206-L224

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_ed.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcIntegrationByParts
import Definitions.hex_79.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqEuclideanIntegralOfSupportInChart
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_e3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSmoothPartitionUnityHolAtlasStatement
import Definitions.hex_8a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompactStatement
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Definitions.hex_a1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonicStatement
import Definitions.hex_f8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePullbackFormLocalCoordinatesStatement
import Definitions.hex_b8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStandardVolumeFormProductStatement
import Definitions.hex_a4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLaplacianLocalFormulaSphereStatement
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcVanishesOffSupportStatement
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPullbackFunctionFamilyAtlasStatement
import Definitions.hex_d9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralProductFubiniComplexLineStatement
import Definitions.hex_e9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFibreIntegralCutoffStatement
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegralConstantFamily
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral
import Theorems.hex_e1.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_fib

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory Filter
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique

theorem GlobalTheory.BcUnique.integral_fib_add_const : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (A : HolAtlas M 1) (α β : (famAtlas A).Fld), (famAtlas A).IsRealForm 1 α → (famAtlas A).IsRealForm 1 β → (∀ x, (famAtlas A).ddc α x + (famAtlas A).ddc β x = 0) → ∀ t t' : OnePoint ℂ, A.integral ((famAtlas A).pullback A (fib t) α) + A.integral ((famAtlas A).pullback A (fib t) β) = A.integral ((famAtlas A).pullback A (fib t') α) + A.integral ((famAtlas A).pullback A (fib t') β) := by sorry

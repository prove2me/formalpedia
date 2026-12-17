-- Prove2me | Theorems.hex_60.hex_18.Thm_GlobalTheory_FibGlob_integral_eq_of_fibre
-- name    : GlobalTheory.FibGlob.integral_eq_of_fibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:13:48.858009+00:00
-- url     : https://prove2.me/theorems/6018de18-2295-5f5e-bdf0-5be1f4c84ff7
-- title:
--   Fib Glob: integral eq of fibre
-- statement:
--   The Fib Glob construction uses the integral eq of fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullThird.lean#L117-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullThird.lean#L117-L127

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaF
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalFibPowExplicit
import Definitions.hex_ad.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlas
import Definitions.hex_77.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneous
import Definitions.hex_a2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSlopeEventuallyEq
import Definitions.hex_e6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_C1FDetMetricEqChernOne
import Definitions.hex_f7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartitionAndAdditivity
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
import Definitions.hex_48.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprEqZeroOfCardNe
import Definitions.hex_bd.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasPullbackEqChartExpression
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackComplexFormsLinearMapComp
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernTensorAdd
import Definitions.hex_1d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernRealClosed
import Definitions.hex_d3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernRealClosed
import Definitions.hex_68.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsMapHolomorphic
import Definitions.hex_68.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoGradedDeterminantIsometric
import Definitions.hex_dd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernOneEqNegDdcLogDet
import Definitions.hex_af.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifference
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Definitions.hex_3d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLastMeasMeasurePreserving
import Definitions.hex_af.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThird
import Theorems.hex_d2.hex_79.Thm_GlobalTheory_CovTop_Deep_Good_rd
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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
open Set Filter Topology MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.LocFub GlobalTheory.FibTriv GlobalTheory.FormPartition
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FibGlob
variable {M : Type} [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (A : HolAtlas M n)

theorem GlobalTheory.FibGlob.integral_eq_of_fibre [CompactSpace M] {N : Type} [TopologicalSpace N] [SecondCountableTopology N] [MeasurableSpace N]
    [BorelSpace N] [CompactSpace N] (A' : HolAtlas N (n + 1)) {α : A'.Fld} (hα : A'.IsForm α) (j : A'.ι)
    (h0 : ∀ ε : ℤˣ, A'.part α ε (A'.e j).sourceᶜ = 0) {β : A.Fld} (hβ : A.IsForm β) (i : A.ι)
    (h1 : ∀ ε : ℤˣ, A.part β ε (A.e i).sourceᶜ = 0) (h : ∀ z, ∫ s : ℂ, rd A' α j (prodPt z s) = rd A β i z) :
    A'.integral α = A.integral β := by sorry

-- Prove2me | Theorems.hex_4f.hex_d8.Thm_GlobalTheory_LowerInterp_pair_of
-- name    : GlobalTheory.LowerInterp.pair_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T11:10:42.167727+00:00
-- url     : https://prove2.me/theorems/4fd82ed8-002f-5614-90b9-5777f00d4671
-- title:
--   Lower Interp: pair of
-- statement:
--   The Lower Interp construction uses the pair of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LoweredWeightInterpolationAtPoints.lean#L139-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LoweredWeightInterpolationAtPoints.lean#L139-L149

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_94.hex_62.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_IndCount
import Definitions.hex_c0.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_JetsPf
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_KronHolPsiInterpInterpC
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_98.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CurvAndMarginClosed
import Definitions.hex_74.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BddMulProd
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_bb.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LoweredWeightInterpolationAtPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.LowerInterp
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.LowerInterp.pair_of {Ψ : Finset (E →+* ℂ)} {r p0 : ℕ} {la : Wt Ψ r} {a : ℤ} (ha : 0 ≤ a)
    (h : GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds.GapsGe p0 la a) {c : ℝ} (hp : GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds.PairGe la c) (τ : Ψ) (i j : Fin r)
    (hi : (i : ℕ) < p0) (hj : p0 ≤ (j : ℕ)) : c ≤ (la τ j : ℝ) - (la τ i : ℝ) := by sorry

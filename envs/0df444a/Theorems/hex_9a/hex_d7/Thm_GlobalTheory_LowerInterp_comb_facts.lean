-- Prove2me | Theorems.hex_9a.hex_d7.Thm_GlobalTheory_LowerInterp_comb_facts
-- name    : GlobalTheory.LowerInterp.comb_facts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T11:10:39.611117+00:00
-- url     : https://prove2.me/theorems/9ad75be0-2ba5-5565-9a6b-0534426d2ab4
-- title:
--   Lower Interp: comb facts
-- statement:
--   The Lower Interp construction uses the comb facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LoweredWeightInterpolationAtPoints.lean#L151-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LoweredWeightInterpolationAtPoints.lean#L151-L182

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
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.LowerInterp.comb_facts {Ψ : Finset (E →+* ℂ)} {r p0 : ℕ} (s c : ℕ) {A L la : Wt Ψ r} {b : ℝ}
    (hA : GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds.GapsGe p0 A 0) (hL : GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds.GapsGe p0 L 1)
    (hpA : GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds.PairGe A 1) (hpL : GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds.PairGe L b)
    (hla : ∀ τ k, la τ k = A τ k + (c : ℤ) * L τ k - GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds.deMul Ψ r p0 s τ k) :
    (∀ τ (i j : Fin r), i ≤ j → (j : ℕ) < p0 → la τ j ≤ la τ i) ∧
    (∀ τ (i j : Fin r), p0 ≤ (i : ℕ) → i ≤ j → la τ j ≤ la τ i) ∧
    (∀ τ (i j : Fin r), (i : ℕ) < p0 → p0 ≤ (j : ℕ) → 1 + c * b - s ≤ (la τ j : ℝ) - (la τ i : ℝ)) := by sorry

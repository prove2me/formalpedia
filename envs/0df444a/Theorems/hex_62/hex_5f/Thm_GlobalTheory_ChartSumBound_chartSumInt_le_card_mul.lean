-- Prove2me | Theorems.hex_62.hex_5f.Thm_GlobalTheory_ChartSumBound_chartSumInt_le_card_mul
-- name    : GlobalTheory.ChartSumBound.chartSumInt_le_card_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:43:28.979903+00:00
-- url     : https://prove2.me/theorems/625f8e78-c42f-5381-bcdd-cf7e8b6214da
-- title:
--   Chart Sum Bound: chart Sum Int le card mul
-- statement:
--   The Chart Sum Bound construction uses the chart Sum Int le card mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSumIntegralLeMongeAmpere.lean#L96-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSumIntegralLeMongeAmpere.lean#L96-L142

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSumIntegralLeMongeAmpere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.ChartSumBound

theorem GlobalTheory.ChartSumBound.chartSumInt_le_card_mul :
    ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
      [BorelSpace Y] (B : FinHolAtlas n Y) (Ψ : LocPot Y), IsPotential B Ψ → IsPsh B Ψ →
      ∀ (U : Set Y) (g : Y → ℝ≥0∞), Measurable g →
        chartSumInt B Ψ U g ≤ (B.n : ℝ≥0∞) * ∫⁻ y, g y ∂maMeasure B (fun _ => Ψ) := by sorry

-- Prove2me | Theorems.hex_bf.hex_be.Thm_GlobalTheory_ChartSumBound_move_le
-- name    : GlobalTheory.ChartSumBound.move_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:43:35.552158+00:00
-- url     : https://prove2.me/theorems/bfbe55c4-4978-55cf-983c-5311c807c5db
-- title:
--   Chart Sum Bound: move le
-- statement:
--   The Chart Sum Bound construction uses the move le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSumIntegralLeMongeAmpere.lean#L12-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSumIntegralLeMongeAmpere.lean#L12-L68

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

theorem GlobalTheory.ChartSumBound.move_le {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (B : FinHolAtlas n Y) (Ψ : LocPot Y) (hΨ : IsPotential B Ψ) (χ : Y → ℝ)
    (k j : Fin B.n) (hsupp : ∀ y, y ∉ (B.chart k).source → χ y = 0) (g : Y → ℝ≥0∞) :
    ∫⁻ w in (B.chart j).target, ENNReal.ofReal (χ ((B.chart j).symm w)) *
        (g ((B.chart j).symm w) * ‖locDens B (fun _ => Ψ) j w‖ₑ) ≤
      ∫⁻ z in (B.chart k).target, ENNReal.ofReal (χ ((B.chart k).symm z)) *
        (g ((B.chart k).symm z) * ‖locDens B (fun _ => Ψ) k z‖ₑ) := by sorry

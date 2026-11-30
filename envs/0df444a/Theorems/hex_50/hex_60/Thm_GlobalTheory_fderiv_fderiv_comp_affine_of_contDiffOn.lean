-- Prove2me | Theorems.hex_50.hex_60.Thm_GlobalTheory_fderiv_fderiv_comp_affine_of_contDiffOn
-- name    : GlobalTheory.fderiv_fderiv_comp_affine_of_contDiffOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:26:55.930736+00:00
-- url     : https://prove2.me/theorems/5060b4b8-4e7f-413a-b645-d16eca4c07ac
-- title:
--   Global Theory: fderiv fderiv comp affine of cont Diff On
-- statement:
--   The Global Theory construction uses the fderiv fderiv comp affine of cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicLogGrowthExtension.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicLogGrowthExtension.lean#L10-L33

import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDiscStatement
import Definitions.hex_01.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogGrowthExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.fderiv_fderiv_comp_affine_of_contDiffOn {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (a : E) (L : ℂ →L[ℝ] E) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (ζ : ℂ) (hζ : a + L ζ ∈ U) (u v : ℂ) :
    fderiv ℝ (fderiv ℝ (fun y => f (a + L y))) ζ u v =
      fderiv ℝ (fderiv ℝ f) (a + L ζ) (L u) (L v) := by sorry

-- Prove2me | Theorems.hex_65.hex_8b.Thm_GlobalTheory_ConvSeries_mem_of_conv_gaussian
-- name    : GlobalTheory.ConvSeries.mem_of_conv_gaussian
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:26:05.812489+00:00
-- url     : https://prove2.me/theorems/658b7050-0f54-5d4c-854d-ea5265b2767d
-- title:
--   Conv Series: mem of conv gaussian
-- statement:
--   The Conv Series construction uses the mem of conv gaussian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfClosedSubmoduleGaussianConvolution.lean#L14-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfClosedSubmoduleGaussianConvolution.lean#L14-L43

import Mathlib
import Definitions.hex_76.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowForm
import Definitions.hex_1e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianMulMultilinearDiagonalMemSchwartzSubmoduStatement
import Definitions.hex_9e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumGaussianConvolutionSeriesTermIntegralStatement
import Definitions.hex_3b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSeminormGaussianConvolutionSeriesTermStatement
import Definitions.hex_d1.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSchwartzOfSummableSeminormsStatement
import Definitions.hex_f1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfClosedSubmoduleGaussianConvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FourierTransform MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.ConvSeries

theorem GlobalTheory.ConvSeries.mem_of_conv_gaussian : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Submodule ℂ (SchwartzMap E ℂ)), IsClosed (M : Set (SchwartzMap E ℂ)) →
    (∀ (ℓ : E →L[ℝ] ℝ) (f f₁ : SchwartzMap E ℂ), f ∈ M → (∀ x, f₁ x = (ℓ x : ℂ) * f x) → f₁ ∈ M) →
    ∀ (b c : ℝ), 0 < b → 0 < c →
    (∀ g : SchwartzMap E ℂ, (∀ y, g y = Complex.exp (-((c * ‖y‖ ^ 2 : ℝ) : ℂ))) → g ∈ M) →
    ∀ (h u : SchwartzMap E ℂ),
      (∀ y, u y = ∫ a, Complex.exp (-((b * ‖a‖ ^ 2 : ℝ) : ℂ)) * h a * Complex.exp (-((c * ‖y - a‖ ^ 2 : ℝ) : ℂ))) →
      u ∈ M := by sorry

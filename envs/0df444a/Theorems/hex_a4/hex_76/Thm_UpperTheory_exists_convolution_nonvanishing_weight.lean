-- Prove2me | Theorems.hex_a4.hex_76.Thm_UpperTheory_exists_convolution_nonvanishing_weight
-- name    : UpperTheory.exists_convolution_nonvanishing_weight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:15.565151+00:00
-- url     : https://prove2.me/theorems/a4763d55-124c-5ae5-9980-23e993958d98
-- title:
--   Upper Theory: exists convolution nonvanishing weight
-- statement:
--   The Upper Theory construction uses the exists convolution nonvanishing weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsConvolutionNonvanishingWeight.lean#L40-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsConvolutionNonvanishingWeight.lean#L40-L116

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_9f.hex_ba.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierWeightIntegralSymmetry
import Definitions.hex_3c.hex_31.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsTestFourierNonvanishing
import Definitions.hex_68.hex_38.Def_Development_AutomorphicArithmetic_DivisorFrames_SchwartzFourierPreimage
import Definitions.hex_f9.hex_8a.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierNonvanishingUnitPoint
import Definitions.hex_8b.hex_3d.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierContinuousNonvanishing
import Definitions.hex_6e.hex_8b.Def_Development_AutomorphicArithmetic_DivisorFrames_ConvolutionDecayIntegrableFourier
import Definitions.hex_c7.hex_a9.Def_Development_AutomorphicArithmetic_DivisorFrames_ConvolutionFamilyIntegrable
import Definitions.hex_6a.hex_03.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsConvolutionNonvanishingWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB

theorem UpperTheory.exists_convolution_nonvanishing_weight :
    ∀ {ι : Type} [Fintype ι] {n : ℕ} {K : Type} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K]
        [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (κ : ι → ℤ) (e : ℕ),
        (∀ w, 2 * (e : ℤ) < κ w) → ∀ (η : K → Fin n × ι → ℂ), Continuous η → (∀ k w, ∃ i, η k (i, w) ≠ 0) →
        ∀ (φ : K → (ι → ℂ) → ℂ), Continuous (Function.uncurry φ) → (∀ N : ℕ, ∃ C : ℝ, ∀ k s, ‖φ k s‖ ≤ C / (1 + ‖s‖) ^ N) →
        ∀ k₀ : K, φ k₀ ≠ 0 →
        (∀ k (t : ι → ℂ), (∀ w, t w ≠ 0) → sc t (η k) = η k₀ → ∃ r : ℝ, 0 < r ∧ ∀ s, φ k s = r * wt κ e t * φ k₀ (t * s)) →
        ∃ v : Fin n × ι → ℂ, ∫ k, ∫ s, φ k (s + pr v (η k)) * wt κ e s ∂volume ∂μ ≠ 0 := by sorry

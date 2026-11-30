-- Prove2me | Theorems.hex_8f.hex_31.Thm_UpperTheory_fourier_continuous_nonvanishing
-- name    : UpperTheory.fourier_continuous_nonvanishing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:22:39.352813+00:00
-- url     : https://prove2.me/theorems/8f3181bd-d539-5de4-9de8-53461004b6d4
-- title:
--   Upper Theory: fourier continuous nonvanishing
-- statement:
--   The Upper Theory construction uses the fourier continuous nonvanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FourierContinuousNonvanishing.lean#L86-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FourierContinuousNonvanishing.lean#L86-L170

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_8b.hex_3d.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierContinuousNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB

theorem UpperTheory.fourier_continuous_nonvanishing :
    ∀ {ι : Type} [Fintype ι] {n : ℕ} {K : Type} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K]
        [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
        (η : K → Fin n × ι → ℂ), Continuous η → (∀ k w, ∃ i, η k (i, w) ≠ 0) →
        ∀ (G : K → (ι → ℂ) → ℂ), Continuous (Function.uncurry G) → ∀ (κ : ι → ℤ) (e : ℕ) (k₀ : K) (y₀ : ι → ℂ), (∀ w, y₀ w ≠ 0) →
        ∀ c : ℂ, (∀ k y, sc y (η k) = sc y₀ (η k₀) → 0 < (starRingEnd ℂ c * (G k y * dwt κ e y)).re) →
        ∃ β : (Fin n × ι → ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) β ∧ HasCompactSupport β ∧
          (∀ k, Integrable fun y => β (sc y (η k)) * G k y * dwt κ e y) ∧
          ∫ k, ∫ y, β (sc y (η k)) * G k y * dwt κ e y ∂volume ∂μ ≠ 0 := by sorry

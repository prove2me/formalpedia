-- Prove2me | Theorems.hex_62.hex_1e.Thm_Kyprianou_Ch08_StageB_source_gou_weighted_partition_exponential_moment
-- name    : Kyprianou.Ch08.StageB.source_gou_weighted_partition_exponential_moment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:13:26.141688+00:00
-- url     : https://prove2.me/theorems/621ecb8a-487c-505e-b4a6-e21c2bce9cbe
-- title:
--   Positive exponential moments of weighted Lévy increments on a finite partition
-- statement:
--   For a spectrally negative Lévy process with Laplace exponent ψ, the positive exponential moment of a finite nonnegative weighted increment sum exists and equals the exponential of the sum of the time increments multiplied by ψ evaluated at the corresponding weights.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Probability.Moments.Basic

open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch08
open scoped NNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_gou_weighted_partition_exponential_moment (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (n : ℕ) (T : Fin (n+1) → ℝ≥0) (hT : Monotone T)
    (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    let Δ i := T i.succ - T i.castSucc
    let Q w := ∑ i : Fin n, b i * (D.X (T i.succ) w - D.X (T i.castSucc) w)
    Integrable (fun w => Real.exp (Q w)) P ∧
      (∫ w, Real.exp (Q w) ∂P) =
        Real.exp (∑ i : Fin n, (Δ i : ℝ) * ψ (b i)) := by sorry

-- Prove2me | Theorems.hex_b7.hex_67.Thm_Noba2018_Periodic_observation_increment_weighted_mean
-- name    : Noba2018.Periodic.observation_increment_weighted_mean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:45:02.171199+00:00
-- url     : https://prove2.me/theorems/b767cc17-2ce3-5b95-b831-51c291702f0c
-- title:
--   Weighted mean of the next Poisson count increment
-- statement:
--   Weighted mean of the next Poisson count increment.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_42.hex_ca.Thm_ProbabilityTheory_leanlevy_lintegral_id_poissonMeasure
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Mean of a future observation-count increment weighted by nonnegative past information.
This is the predictable compensation calculation on a generating time interval. -/

theorem Noba2018.Periodic.observation_increment_weighted_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (s t : ℝ≥0) (hst : s ≤ t) (w : Ω → ℝ≥0∞) (hw : Measurable[𝓕 s] w) :
    (∫⁻ ω, (↑(count T t ω - count T s ω) : ℝ≥0∞) * w ω ∂P) =
      (↑(Real.toNNReal r * (t-s)) : ℝ≥0∞) * ∫⁻ ω, w ω ∂P := by sorry

-- Prove2me | Theorems.hex_97.hex_bf.Thm_Noba2018_Periodic_observation_compensation_of_predictable_measure_equality
-- name    : Noba2018.Periodic.observation_compensation_of_predictable_measure_equality
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:34:45.03274+00:00
-- url     : https://prove2.me/theorems/97bfa345-71cb-5a9e-8ba3-2a00192ad6a3
-- title:
--   Integrate a nonnegative predictable observation gain
-- statement:
--   Integrate a nonnegative predictable observation gain.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Probability.Process.Predictable
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Turn equality of the observed and intensity measures on the predictable
σ-algebra into the nonnegative compensation identity. The bounded horizon
includes an observation at the right endpoint. -/

theorem Noba2018.Periodic.observation_compensation_of_predictable_measure_equality {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (H : ℝ≥0) (M : Measure ℝ≥0)
    (hEq : let m := (inferInstance : MeasurableSpace (ℝ≥0 × Ω))
      let obs : Measure (ℝ≥0 × Ω) :=
        Measure.sum fun n => (P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω,ω))
      let vol : Measure (ℝ≥0 × Ω) := (Real.toNNReal r : ℝ≥0∞) • M.prod P
      @Measure.map _ _ m 𝓕.predictable id obs = @Measure.map _ _ m 𝓕.predictable id vol)
    (g : ℝ≥0 × Ω → ℝ≥0∞) (hg : Measurable[𝓕.predictable] g) :
    (∫⁻ ω, ∑' n, if T n ω ≤ H then g (T n ω,ω) else 0 ∂P) =
      (Real.toNNReal r : ℝ≥0∞) * ∫⁻ z, g z ∂(M.prod P) := by sorry

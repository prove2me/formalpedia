-- Prove2me | Theorems.hex_a0.hex_ee.Thm_Noba2018_Periodic_clock_properties
-- name    : Noba2018.Periodic.clock_properties
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:41:32.39115+00:00
-- url     : https://prove2.me/theorems/a0ee29cc-5bee-5282-9e67-32f243789632
-- title:
--   Section 2: observation times and absence of simultaneous jumps
-- statement:
--   Every interarrival, including the first, has the exponential law of rate r. Almost surely the risk process has no jump at any observation time.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Section 2.2.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem clock_properties {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (hr : 0 < r) (T : ℕ → Ω → ℝ≥0)
    (hT : IsObservationClock L r T) :
    (∀ n, HasLaw (fun ω => ((T (n+1) ω : ℝ)-(T n ω : ℝ)))
      (expMeasure r) P) ∧
    HasLaw (fun ω => (T 0 ω : ℝ)) (expMeasure r) P ∧
    (∀ᵐ ω ∂P, ∀ n, ContinuousAt (fun t : ℝ≥0 => L.X t ω) (T n ω)) := by
  sorry

end Noba2018.Periodic

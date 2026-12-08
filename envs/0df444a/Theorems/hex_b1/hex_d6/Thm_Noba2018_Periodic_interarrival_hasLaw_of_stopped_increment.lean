-- Prove2me | Theorems.hex_b1.hex_d6.Thm_Noba2018_Periodic_interarrival_hasLaw_of_stopped_increment
-- name    : Noba2018.Periodic.interarrival_hasLaw_of_stopped_increment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:40.409515+00:00
-- url     : https://prove2.me/theorems/b1d6a69e-aca4-5552-81e7-d0574843d8c8
-- title:
--   Exponential observation gaps from the count restart law
-- statement:
--   The gap after an observation is exponential when the count over each shifted interval has its corresponding Poisson law. This follows by evaluating the probability of a zero count.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- After an observation has occurred, having no new observations in a time
interval is exactly the survival event for the next interarrival gap. This
transfers the stopped Poisson increment law into the exponential gap law. -/

theorem Noba2018.Periodic.interarrival_hasLaw_of_stopped_increment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω)
    (hInc : ∀ n : ℕ, ∀ u : ℝ≥0,
      HasLaw (fun ω => count T (T n ω+u) ω-count T (T n ω) ω)
        (poissonMeasure (Real.toNNReal r*u)) P)
    (n : ℕ) :
    HasLaw (fun ω => (T (n+1) ω : ℝ)-(T n ω : ℝ)) (expMeasure r) P := by sorry

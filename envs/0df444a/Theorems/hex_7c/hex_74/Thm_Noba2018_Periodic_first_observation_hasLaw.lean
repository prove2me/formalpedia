-- Prove2me | Theorems.hex_7c.hex_74.Thm_Noba2018_Periodic_first_observation_hasLaw
-- name    : Noba2018.Periodic.first_observation_hasLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:31.788129+00:00
-- url     : https://prove2.me/theorems/7c743c04-8844-50d6-8f26-6e2380813d3e
-- title:
--   First observation has the exponential law
-- statement:
--   The time to the first actual rate-r Poisson observation has the exponential distribution with rate r.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- The probability of no observations by time t is the zero-count Poisson mass.
Consequently the first observation, as a real random variable, has the source
exponential distribution. -/

theorem Noba2018.Periodic.first_observation_hasLaw {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) :
    HasLaw (fun ω => (T 0 ω : ℝ)) (expMeasure r) P := by sorry

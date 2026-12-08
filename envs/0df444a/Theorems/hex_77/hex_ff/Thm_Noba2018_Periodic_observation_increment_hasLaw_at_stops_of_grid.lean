-- Prove2me | Theorems.hex_77.hex_ff.Thm_Noba2018_Periodic_observation_increment_hasLaw_at_stops_of_grid
-- name    : Noba2018.Periodic.observation_increment_hasLaw_at_stops_of_grid
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:33.880866+00:00
-- url     : https://prove2.me/theorems/77ff189e-9c2f-5796-a312-b10183f7b874
-- title:
--   Observation count law after a finite stopping time
-- statement:
--   A Poisson count with locally constant paths on the right has the same future-increment law at a finite stopping time as at the grid stops that approximate it.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_68.hex_cd.Thm_AvramDividend_Classical_bounded_stopping_dyadic_grid_approximation

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Extend finite stopping-grid increment laws to any actual finite stopping time.
The sample path count is locally constant from the right, so the approximation
gives eventual equality of the random increments, not merely a weak limit. -/

theorem Noba2018.Periodic.observation_increment_hasLaw_at_stops_of_grid {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω)
    (hRight : ∀ ω t, (fun s => count T s ω) =ᶠ[𝓝[Ici t] t] (fun _ => count T t ω))
    (hGridLaw : ∀ S : Ω → ℝ≥0, ∀ grid : Finset ℝ≥0, (∀ ω, S ω ∈ grid) →
      (∀ s ∈ grid, MeasurableSet[𝓕 s] {ω | S ω = s}) → ∀ u : ℝ≥0,
      HasLaw (fun ω => count T (S ω+u) ω-count T (S ω) ω)
        (poissonMeasure (Real.toNNReal r*u)) P)
    (hLim : ∀ (ν : Measure ℕ) (K : ℕ → Ω → ℕ) (Y : Ω → ℕ),
      (∀ n, Measurable (K n)) → Measurable Y → (∀ n, HasLaw (K n) ν P) →
      (∀ ω, ∀ᶠ n in atTop, K n ω = Y ω) → HasLaw Y ν P)
    (S : Ω → ℝ≥0) (hmS : Measurable S)
    (hStop : IsStoppingTime 𝓕 (fun ω => (S ω : WithTop ℝ≥0))) (u : ℝ≥0) :
    HasLaw (fun ω => count T (S ω+u) ω-count T (S ω) ω)
      (poissonMeasure (Real.toNNReal r*u)) P := by sorry

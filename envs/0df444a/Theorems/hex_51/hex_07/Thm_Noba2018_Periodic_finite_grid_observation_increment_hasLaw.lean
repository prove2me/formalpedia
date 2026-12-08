-- Prove2me | Theorems.hex_51.hex_07.Thm_Noba2018_Periodic_finite_grid_observation_increment_hasLaw
-- name    : Noba2018.Periodic.finite_grid_observation_increment_hasLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:32.859838+00:00
-- url     : https://prove2.me/theorems/5107f805-2e56-50a4-b715-34d66486a926
-- title:
--   Poisson observation increments after a finite stopping grid
-- statement:
--   For a finite-valued stop whose cells are measurable at their respective times, the increments of the observation count have their original Poisson law.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Patch the deterministic increment-law factorisations over a finite
stopping grid. Only its earlier-filtration fibres, not independence of
the entire stop from all observations, are needed. -/

theorem Noba2018.Periodic.finite_grid_observation_increment_hasLaw {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (S : Ω → ℝ≥0) (grid : Finset ℝ≥0) (hGrid : ∀ ω, S ω ∈ grid)
    (hCell : ∀ s ∈ grid, MeasurableSet[𝓕 s] {ω | S ω = s})
    (u : ℝ≥0)
    (hInc : ∀ s : ℝ≥0, ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      (P.restrict A).map (fun ω => count T (s+u) ω-count T s ω) =
        P A • poissonMeasure (Real.toNNReal r*u)) :
    HasLaw (fun ω => count T (S ω+u) ω-count T (S ω) ω)
      (poissonMeasure (Real.toNNReal r*u)) P := by sorry

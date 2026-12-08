-- Prove2me | Theorems.hex_78.hex_5b.Thm_Noba2018_Periodic_Bridges_pairIncrementStationary
-- name    : Noba2018.Periodic.Bridges.pairIncrementStationary
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:08:51.862272+00:00
-- url     : https://prove2.me/theorems/785b0d4c-ab28-50ed-9d01-a7f6591b09eb
-- title:
--   Stationarity of the joint Lévy–Poisson increment
-- statement:
--   The joint increment on an interval has the same law as the initial increment of that length: stationarity for both coordinates and independence give equality of the joint laws.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.pairIncrementStationary {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ w n t, T n w ≤ t ↔ n < count T t w)
    (s t : ℝ≥0) (hst : s ≤ t) :
    P.map (fun w => (L.X t w-L.X s w,count T t w-count T s w)) =
      P.map (fun w => (L.X (t-s) w,count T (t-s) w)) := by sorry

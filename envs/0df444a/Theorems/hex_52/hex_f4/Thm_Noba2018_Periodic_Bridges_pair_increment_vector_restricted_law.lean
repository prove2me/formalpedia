-- Prove2me | Theorems.hex_52.hex_f4.Thm_Noba2018_Periodic_Bridges_pair_increment_vector_restricted_law
-- name    : Noba2018.Periodic.Bridges.pair_increment_vector_restricted_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:41:31.788275+00:00
-- url     : https://prove2.me/theorems/52f4f5a8-1856-5c8e-bd91-02944463dfb4
-- title:
--   Restricted law of paired increments on deterministic grids
-- statement:
--   Combine independent future joint Lévy–Poisson increments with stationarity and restriction to the earlier event.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Theorems.hex_78.hex_5b.Thm_Noba2018_Periodic_Bridges_pairIncrementStationary
import Theorems.hex_56.hex_8e.Thm_Noba2018_Periodic_Bridges_filteredIncrementVectorProduct
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.pair_increment_vector_restricted_law {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ w n t, T n w ≤ t ↔ n < count T t w)
    (s : ℝ≥0) (t : ℕ → ℝ≥0) (ht : Monotone t)
    (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) (n : ℕ) :
    (P.restrict A).map (fun w (i : Fin n) =>
      (L.X (s+t (i+1)) w-L.X (s+t i) w,count T (s+t (i+1)) w-count T (s+t i) w)) =
    P A • P.map (fun w (i : Fin n) =>
      (L.X (t (i+1)) w-L.X (t i) w,count T (t (i+1)) w-count T (t i) w)) := by sorry

-- Prove2me | Theorems.hex_48.hex_e2.Thm_Noba2018_Periodic_Bridges_pair_deterministic_restart
-- name    : Noba2018.Periodic.Bridges.pair_deterministic_restart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:54:09.916486+00:00
-- url     : https://prove2.me/theorems/48e2bf4b-634e-5904-8db1-4b50fffe5390
-- title:
--   Joint Lévy–Poisson restart at deterministic times
-- statement:
--   Extend equality on finite-dimensional measurable cylinders to the complete pair of shifted paths.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic
import Theorems.hex_b3.hex_14.Thm_Noba2018_Periodic_Bridges_pair_coordinate_vector_restricted_law
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.pair_deterministic_restart {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ w n t, T n w ≤ t ↔ n < count T t w)
    (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    (P.restrict A).map (fun w u =>
      (L.X (s+u) w - L.X s w,count T (s+u) w - count T s w)) =
        P A • P.map (fun w u => (L.X u w,count T u w)) := by sorry

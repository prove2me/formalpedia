-- Prove2me | Theorems.hex_b3.hex_14.Thm_Noba2018_Periodic_Bridges_pair_coordinate_vector_restricted_law
-- name    : Noba2018.Periodic.Bridges.pair_coordinate_vector_restricted_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:47:38.757559+00:00
-- url     : https://prove2.me/theorems/b31482b4-3983-5f54-8712-962b6deb4765
-- title:
--   Restricted law of finite paired path vectors
-- statement:
--   Apply the cumulative sum map to paired increments to recover finite-dimensional distributions of the shifted paths.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
import Theorems.hex_52.hex_f4.Thm_Noba2018_Periodic_Bridges_pair_increment_vector_restricted_law
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.pair_coordinate_vector_restricted_law {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ w n t, T n w ≤ t ↔ n < count T t w)
    (s : ℝ≥0) (t : ℕ → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0)
    (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) (n : ℕ) :
    (P.restrict A).map (fun w (i : Fin n) =>
      (L.X (s+t (i+1)) w-L.X s w,count T (s+t (i+1)) w-count T s w)) =
    P A • P.map (fun w (i : Fin n) => (L.X (t (i+1)) w,count T (t (i+1)) w)) := by sorry

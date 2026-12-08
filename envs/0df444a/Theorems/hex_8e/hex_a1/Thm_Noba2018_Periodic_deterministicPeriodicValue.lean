-- Prove2me | Theorems.hex_8e.hex_a1.Thm_Noba2018_Periodic_deterministicPeriodicValue
-- name    : Noba2018.Periodic.deterministicPeriodicValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:35:30.278421+00:00
-- url     : https://prove2.me/theorems/8ea16e31-d8db-57f2-87bd-aeb3d21a9baf
-- title:
--   Exact periodic value of the deterministic zero barrier
-- statement:
--   Combine the first exponential wait with the discounted drift cash accumulated across all observation intervals.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_b1.hex_9e.Thm_Noba2018_Periodic_deterministicPeriodicGeometry
import Theorems.hex_d1.hex_1f.Thm_Noba2018_Periodic_forwardWaitZeroDriftCash
import Theorems.hex_29.hex_86.Thm_Noba2018_Periodic_initialAndDriftCashAssembly
import Theorems.hex_ba.hex_6f.Thm_Noba2018_Periodic_expDiscountMoment

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.deterministicPeriodicValue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (T : ℕ → Ω → ℝ≥0) (r q x : ℝ)
    (hT : IsObservationClock L r T) (hq : 0 < q) (hx : 0 ≤ x) (hc : 0 ≤ L.c)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω)
    (hPath : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, L.X t ω = L.c*(t : ℝ))
    (hFirst : HasLaw (fun ω => (T 0 ω : ℝ)) (expMeasure r) P) :
    actualBarrier L q x 0 T = ENNReal.ofReal (r/(q+r)*(x+L.c/q)) := by sorry

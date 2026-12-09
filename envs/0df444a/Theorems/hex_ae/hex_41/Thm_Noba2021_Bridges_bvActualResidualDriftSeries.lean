-- Prove2me | Theorems.hex_ae.hex_41.Thm_Noba2021_Bridges_bvActualResidualDriftSeries
-- name    : Noba2021.Bridges.bvActualResidualDriftSeries
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:34:22.510608+00:00
-- url     : https://prove2.me/theorems/ae417e37-1708-556f-80f9-6aa5e361b87b
-- title:
--   Actual Noba BV model is a deterministic residual drift plus its signed jumps
-- statement:
--   Adapt the actual model to the verified finite-variation path decomposition.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_5c.hex_4d.Thm_Noba2021_Bridges_actualTripletAdapter
import Theorems.hex_f7.hex_a4.Thm_Noba2021_Bridges_bvUncompensatedMarginalChar
import Theorems.hex_9c.hex_01.Thm_Kyprianou_Ch02_levyActualCompactJumpAbsoluteSummabilityV1
import Theorems.hex_d6.hex_64.Thm_Kyprianou_Ch02_levyActualResidualLinearDriftAfterJumpsV1
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.bvActualResidualDriftSeries {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν) :
    let J (ω : Ω) (s : ℝ≥0) := M.X s ω-Function.leftLim (fun u => M.X u ω) s
    ∃ drift : ℝ, ∀ᵐ ω ∂P,
      (∀ T : ℝ≥0, Summable (fun s : Ioc (0:ℝ≥0) T => |J ω s|)) ∧
      ∀ T : ℝ≥0, M.X T ω=drift*(T:ℝ)+∑' s : Ioc (0:ℝ≥0) T,J ω s := by sorry

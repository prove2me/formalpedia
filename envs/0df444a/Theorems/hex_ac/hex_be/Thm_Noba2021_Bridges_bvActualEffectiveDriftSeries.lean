-- Prove2me | Theorems.hex_ac.hex_be.Thm_Noba2021_Bridges_bvActualEffectiveDriftSeries
-- name    : Noba2021.Bridges.bvActualEffectiveDriftSeries
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:41:55.762341+00:00
-- url     : https://prove2.me/theorems/acbe4587-5d0d-5dfb-9877-35d3de49018c
-- title:
--   The actual signed jump decomposition has the effective drift coefficient
-- statement:
--   The residual drift is the almost-everywhere path derivative; stationarity and the weak small-time limit identify it exactly.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.bvActualEffectiveDriftSeries {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν) :
    let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
    let J (ω : Ω) (s : ℝ≥0) := M.X s ω-Function.leftLim (fun u => M.X u ω) s
    ∀ᵐ ω ∂P,
      (∀ T : ℝ≥0, Summable (fun s : Ioc (0:ℝ≥0) T => |J ω s|)) ∧
      ∀ T : ℝ≥0, M.X T ω=b*(T:ℝ)+∑' s : Ioc (0:ℝ≥0) T,J ω s := by sorry

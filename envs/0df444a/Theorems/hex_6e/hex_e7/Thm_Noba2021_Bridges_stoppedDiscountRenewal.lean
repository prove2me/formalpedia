-- Prove2me | Theorems.hex_6e.hex_e7.Thm_Noba2021_Bridges_stoppedDiscountRenewal
-- name    : Noba2021.Bridges.stoppedDiscountRenewal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:07:12.47525+00:00
-- url     : https://prove2.me/theorems/6ee7f554-135d-51aa-b1fe-0e910100e5f9
-- title:
--   Restarted passage discounts factor at any stopping time
-- statement:
--   Use the stopped future product law and retain the zero discount on infinite stopping times.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_07.hex_31.Thm_Noba2021_Bridges_stoppedFutureDiscountFactor
import Theorems.hex_0e.hex_65.Thm_Noba2021_Bridges_discountAtSumOfTimes
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedDiscountRenewal {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (K : (ℝ≥0 → ℝ) → WithTop ℝ≥0) (hK : Measurable K)
    (q : ℝ) (hq : 0 < q) :
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    let T (ω : Ω) := if τ ω = ⊤ then ⊤ else τ ω+K (fun u => M.X (s ω+u) ω-M.X (s ω) ω)
    (∫ ω, disc q (T ω) ∂P) =
      (∫ ω, disc q (τ ω) ∂P)*(∫ ω, disc q (K (fun u => M.X u ω)) ∂P) := by sorry

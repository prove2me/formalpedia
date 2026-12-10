-- Prove2me | Theorems.hex_ba.hex_66.Thm_Mata2024_Bridges_stoppedFutureOccupationFactor
-- name    : Mata2024.Bridges.stoppedFutureOccupationFactor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:35:36.653959+00:00
-- url     : https://prove2.me/theorems/ba667caf-6a76-5a25-9031-346755421253
-- title:
--   stoppedFutureOccupationFactor
-- statement:
--   Factor discounted expectations of measurable path functionals at an extended stopping time.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_07.hex_31.Thm_Noba2021_Bridges_stoppedFutureDiscountFactor
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.stoppedFutureOccupationFactor {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (G : (ℝ≥0 → ℝ) → ℝ) (hG : Measurable G)
    (q : ℝ) (hq : 0 < q) :
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    (∫ ω, disc q (τ ω)*G (fun u => M.X (s ω+u) ω-M.X (s ω) ω) ∂P) =
      (∫ ω, disc q (τ ω) ∂P)*(∫ ω, G (fun u => M.X u ω) ∂P) := by sorry

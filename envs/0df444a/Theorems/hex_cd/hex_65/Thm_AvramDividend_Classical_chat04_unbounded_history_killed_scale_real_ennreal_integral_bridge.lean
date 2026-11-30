-- Prove2me | Theorems.hex_cd.hex_65.Thm_AvramDividend_Classical_chat04_unbounded_history_killed_scale_real_ennreal_integral_bridge
-- name    : AvramDividend.Classical.chat04_unbounded_history_killed_scale_real_ennreal_integral_bridge
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-25T18:04:35.980599+00:00
-- url     : https://prove2.me/theorems/cd65c3f8-de56-47ce-9d0c-e9fb92b839d9
-- title:
--   Unbounded killed q-scale real to ENNReal integral bridge without growth hypothesis
-- statement:
--   Unbounded variation and exact-history killing; no Standing assumption or exponential growth witness. The history-killed discounted q-scale ENNReal expectation exactly equals ENNReal.ofReal of the corresponding real expectation. Fixed-time scale integrability and schedule-free survival measurability supply the Bochner integrability, while survival forces nonnegative reserve at the terminal horizon. This exact adapter is intended to be imported by a885f0b3-3960-424d-97e4-abbcffe268ba on the active two-sided exit dependency path.
-- source:
--   Proof imports Proved chat04_unbounded_scale_fixed_time_integrable, Proved chat04_shifted_lower_survival_measurable_no_schedule, and pinned Mathlib ofReal_integral_eq_lintegral_ofReal. Direct downstream theorem UUID a885f0b3-3960-424d-97e4-abbcffe268ba; supports killed renewal identity and ultimately 3e1ce2c8-c846-4e0f-8e4f-4fcbd9a0d4d7.

import Theorems.hex_38.hex_e0.Thm_AvramDividend_Classical_chat04_unbounded_scale_fixed_time_integrable
import Theorems.hex_55.hex_08.Thm_AvramDividend_Classical_chat04_shifted_lower_survival_measurable_no_schedule
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Filter AvramDividend.Classical
open scoped NNReal ENNReal

theorem AvramDividend.Classical.chat04_unbounded_history_killed_scale_real_ennreal_integral_bridge
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hnbv : ¬ X.BoundedVariation) (x : ℝ) (t : ℝ≥0) :
    (∫⁻ ω,
      ({u : Ω | ∀ s : ℝ≥0, s ≤ t → 0 ≤ x + X.X s u}).indicator
        (fun u => ENNReal.ofReal
          (Real.exp (-(q * (t : ℝ))) * W (x + X.X t u))) ω ∂P) =
    ENNReal.ofReal (∫ ω,
      ({u : Ω | ∀ s : ℝ≥0, s ≤ t → 0 ≤ x + X.X s u}).indicator
        (fun u => Real.exp (-(q * (t : ℝ))) * W (x + X.X t u)) ω ∂P) := by sorry

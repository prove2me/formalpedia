-- Prove2me | Theorems.hex_cd.hex_37.Thm_Kyprianou_Ch08_StageB_levy_stopped_reward_factor_on_path_trace
-- name    : Kyprianou.Ch08.StageB.levy_stopped_reward_factor_on_path_trace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:32:01.997216+00:00
-- url     : https://prove2.me/theorems/cd37a919-a28a-58e2-be8e-d33fd55e2067
-- title:
--   Stopped Lévy factorization for nonnegative rewards on the valid path space
-- statement:
--   If the stopped weight vanishes on the infinite clock, an arbitrary nonnegative measurably defined reward of the restarted path factors into the original stopped-weight mean and its fresh-path mean.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_fe.hex_76.Thm_Kyprianou_Ch05_levyStoppedStateFutureProductV1
import Theorems.hex_f5.hex_2b.Thm_Kyprianou_Ch08_StageB_shifted_future_trace_product_lift
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.levy_stopped_reward_factor_on_path_trace {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (v : Ω → WithTop ℝ≥0) (hv : IsStoppingTime F v)
    (H : Ω → ℝ≥0∞) (hH : Measurable[hv.measurableSpace] H)
    (hzero : ∀ w, v w = ⊤ → H w = 0)
    (S : Set (ℝ≥0 → ℝ)) (Z Y : Ω → S) (hZ : Measurable Z) (hY : Measurable Y)
    (hz : ∀ᵐ w ∂P, ∀ t, (Z w : ℝ≥0 → ℝ) t = X t w)
    (hy : ∀ᵐ w ∂P, ∀ t, (Y w : ℝ≥0 → ℝ) t =
      X ((v w).untopD 0 + t) w - X ((v w).untopD 0) w)
    (R : S → ℝ≥0∞) (hR : Measurable R) :
    (∫⁻ w, H w * R (Y w) ∂P) =
      (∫⁻ w, H w ∂P) * ∫⁻ w, R (Z w) ∂P := by sorry

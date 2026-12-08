-- Prove2me | Theorems.hex_d1.hex_99.Thm_LoeffenRenaud2010_Bridges_actual_finite_activity_scale_derivative_log_convex
-- name    : LoeffenRenaud2010.Bridges.actual_finite_activity_scale_derivative_log_convex
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:37:36.108968+00:00
-- url     : https://prove2.me/theorems/d199f8f2-db47-5e99-bc66-c76769df53ef
-- title:
--   Theorem 1.2 in the finite-activity zero-Gaussian case
-- statement:
--   The genuine positive-drift scale function is represented by the finite-activity renewal series, and its derivative is a log-convex renewal density.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_finite_activity_scale_derivative_log_convex {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν))
    (hσ : X.σ = 0) (hfinite : X.ν (Iio (0 : ℝ)) < ⊤) :
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) := by
  sorry

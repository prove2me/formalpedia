-- Prove2me | Theorems.hex_d4.hex_36.Thm_AvramDividend_Classical_avram_locmoll_quadratic_weighted_continuous_test
-- name    : AvramDividend.Classical.avram_locmoll_quadratic_weighted_continuous_test
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:57:58.086129+00:00
-- url     : https://prove2.me/theorems/d436a395-9517-502b-a57f-0a5ab25730c8
-- title:
--   Quadratic exponential increment weighted small-time convergence against bounded continuous tests
-- statement:
--   Rescale the law of exp(X_h) by (exp(X_h)-1)^2/h. Against bounded continuous tests its limit is a Gaussian atom of mass σ² at 1 plus the negative jump measure pushed forward with weight (exp(z)-1)^2. This follows from all polynomial moments, including the Gaussian atom, and bounded continuous moment convergence.
-- source:
--   Avram Proposition 4(i); parent 6713655c-edd0-5200-8624-20f536fafab4; proved 4a3dcc9a-1635-4667-8b79-78d38c4e51fb and 321ecde5-0238-4a30-be8c-45cf8833733d.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_quadratic_weighted_continuous_test
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (H : ℝ → ℝ) (hH : Continuous H)
    (M : ℝ) (hM : ∀ z, 0 ≤ z → |H z| ≤ M) :
    Tendsto (fun h : ℝ => (∫ ω, (Real.exp (X.X h.toNNReal ω)-1)^2 *
      H (Real.exp (X.X h.toNNReal ω)) ∂P) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.σ^2 * H 1 +
        ∫ y in Iio (0 : ℝ), (Real.exp y-1)^2 * H (Real.exp y) ∂X.ν)) := by sorry

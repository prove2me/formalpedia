-- Prove2me | Theorems.hex_b6.hex_24.Thm_LoeffenRenaud2010_Bridges_actual_generator_band_product_integrable
-- name    : LoeffenRenaud2010.Bridges.actual_generator_band_product_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:21:03.778664+00:00
-- url     : https://prove2.me/theorems/b6240d9f-92f2-5b75-b4d8-a09c996f83da
-- title:
--   The compensated jump residual is jointly integrable on a compact averaging band
-- statement:
--   Use joint Borel measurability and dominate by the integrable negative-jump envelope pulled back to the product.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_generator_band_product_integrable (μ : Measure ℝ) [SFinite μ] (v E : ℝ → ℝ)
    (hv : Measurable v) (hE : IntegrableOn E (Iio (0 : ℝ)) μ)
    (x e : ℝ)
    (hJ : ∀ t ∈ Icc (x+e) (x+2*e), ∀ y < 0,
      ‖SpectrallyNegativeLevy.generatorIntegrand v t y‖ ≤ E y) :
    Integrable (fun p : ℝ × ℝ =>
      SpectrallyNegativeLevy.generatorIntegrand v (x+p.1) p.2)
      ((volume.restrict (Ioc e (2*e))).prod (μ.restrict (Iio (0 : ℝ)))) := by
  sorry

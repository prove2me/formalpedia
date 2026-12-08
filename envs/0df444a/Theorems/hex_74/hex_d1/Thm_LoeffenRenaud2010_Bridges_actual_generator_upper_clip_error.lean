-- Prove2me | Theorems.hex_74.hex_d1.Thm_LoeffenRenaud2010_Bridges_actual_generator_upper_clip_error
-- name    : LoeffenRenaud2010.Bridges.actual_generator_upper_clip_error
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:21:27.549345+00:00
-- url     : https://prove2.me/theorems/74d19c03-1a38-5ed9-a4b0-72dd34acbe95
-- title:
--   Deep negative clipping changes the generator by at most the tail first moment
-- statement:
--   Only deep negative jumps see the change. The correction is nonnegative and dominated by K times the negative jump size.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_generator_upper_clip_error {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (w f : ℝ → ℝ) (M K x : ℝ) (hM : 0 < M) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hf : Measurable f) (hw : Measurable w)
    (hm : IntegrableOn (fun y : ℝ => |y|) (Iic (-M)) X.ν)
    (hE : ∀ t ≥ -M, f t=w t)
    (hB : ∀ t < -M, 0 ≤ f t-w t ∧ f t-w t ≤ K*(-t))
    (hWi : X.GeneratorIntegrable w x) :
    f x=w x ∧ deriv f x=deriv w x ∧ X.GeneratorIntegrable f x ∧
      X.generator f x ≤ X.generator w x + K*(∫ y in Iic (-M), |y| ∂X.ν) := by
  sorry

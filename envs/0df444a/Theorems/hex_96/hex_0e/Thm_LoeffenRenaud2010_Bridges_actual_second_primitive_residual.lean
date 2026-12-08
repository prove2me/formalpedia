-- Prove2me | Theorems.hex_96.hex_0e.Thm_LoeffenRenaud2010_Bridges_actual_second_primitive_residual
-- name    : LoeffenRenaud2010.Bridges.actual_second_primitive_residual
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:29:14.478493+00:00
-- url     : https://prove2.me/theorems/960eb84e-e6df-5a1e-b547-8e95103d1abc
-- title:
--   The second scale primitive has generator residual equal to surplus
-- statement:
--   Integrate the first residual, justify signed Fubini using the fixed sign of each jump slice, and cancel the Gaussian origin term.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_second_primitive_residual {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hC : ContDiffOn ℝ 1 W (Ioi 0)) (hσ0 : X.σ^2*W 0 = 0)
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))] :
    let I := LoeffenRenaud2010.integratedScale W
    let J := fun t => ∫ s in (0 : ℝ)..t, I s
    (∀ t > 0, X.generator I t-q*I t = 1) →
    ∀ x > 0, X.GeneratorIntegrable J x → X.generator J x-q*J x = x := by
  sorry

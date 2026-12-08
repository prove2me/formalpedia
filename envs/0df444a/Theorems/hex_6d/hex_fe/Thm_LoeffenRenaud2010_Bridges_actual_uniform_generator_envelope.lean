-- Prove2me | Theorems.hex_6d.hex_fe.Thm_LoeffenRenaud2010_Bridges_actual_uniform_generator_envelope
-- name    : LoeffenRenaud2010.Bridges.actual_uniform_generator_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:01:27.252152+00:00
-- url     : https://prove2.me/theorems/6dfe216f-9ed9-5d78-96c4-715a3f549e57
-- title:
--   A single integrable jump envelope works on each positive compact reserve band
-- statement:
--   Bound compensated small jumps by a common quadratic remainder and large marks using affine growth and finite mean.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_uniform_generator_envelope (ν : Measure ℝ) (hν : ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤)
    (hm : LoeffenRenaud2010.finiteMean ν) (v : ℝ → ℝ)
    (hC : ContDiffOn ℝ 1 v (Ioi 0))
    (hL : LoeffenRenaud2010.LocallyLipschitzDerivative v)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hGrow : ∀ t ≤ b, |v t| ≤ A+B*|t|) :
    ∃ E : ℝ → ℝ, IntegrableOn E (Iio (0 : ℝ)) ν ∧
      ∀ x ∈ Icc a b, ∀ y < 0, ‖SpectrallyNegativeLevy.generatorIntegrand v x y‖ ≤ E y := by
  sorry

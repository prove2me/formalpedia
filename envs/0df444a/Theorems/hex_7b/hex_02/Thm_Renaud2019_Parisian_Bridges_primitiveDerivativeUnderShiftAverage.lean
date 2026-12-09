-- Prove2me | Theorems.hex_7b.hex_02.Thm_Renaud2019_Parisian_Bridges_primitiveDerivativeUnderShiftAverage
-- name    : Renaud2019.Parisian.Bridges.primitiveDerivativeUnderShiftAverage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:53:29.057394+00:00
-- url     : https://prove2.me/theorems/7b0283d1-59ae-50e4-abb1-73b004cf706c
-- title:
--   Primitive derivative under shift average
-- statement:
--   The primitive derivative under shift average step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Theorems.hex_c5.hex_ba.Thm_Renaud2019_Parisian_Bridges_averageDerivativeOffOrigin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.primitiveDerivativeUnderShiftAverage (F g ρ : ℝ → ℝ) (ε x : ℝ) (hρ : Measurable ρ)
    (hρI : IntegrableOn ρ (Ioo 0 ε))
    (hF : ∀ y, HasDerivAt F (g y) y) (hg : Measurable g)
    (MF : ℝ≥0) (hLF : LipschitzWith MF F)
    (hFi : ∀ y, IntegrableOn (fun t => ρ t*F (y+t)) (Ioo 0 ε)) :
    let A (f : ℝ → ℝ) (y : ℝ) := ∫ t in Ioo 0 ε, ρ t*f (y+t)
    (∀ y, HasDerivAt (A F) (A g y) y) ∧ (deriv (A F) = A (deriv F)) ∧
    (∀ (M : ℝ≥0) (_ : LipschitzWith M g)
      (_ : ∀ y, IntegrableOn (fun t => ρ t*g (y+t)) (Ioo 0 ε))
      (_ : ∀ y ≠ 0, DifferentiableAt ℝ g y),
      iteratedDeriv 2 (A F) x = A (iteratedDeriv 2 F) x) := by sorry

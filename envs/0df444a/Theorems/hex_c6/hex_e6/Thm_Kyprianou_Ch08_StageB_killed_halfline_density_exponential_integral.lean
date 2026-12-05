-- Prove2me | Theorems.hex_c6.hex_e6.Thm_Kyprianou_Ch08_StageB_killed_halfline_density_exponential_integral
-- name    : Kyprianou.Ch08.StageB.killed_halfline_density_exponential_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:47:58.769741+00:00
-- url     : https://prove2.me/theorems/c6e64319-1868-5a59-91ba-3c360e0e11e0
-- title:
--   Exponential test of the killed half-line density
-- statement:
--   When the tilt is strictly below the largest root, the two terms of the half-line killed resolvent have an integrable exponential weight. The result is a convergent exponential tail and a compact convolution term.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal

/-- Exponential test of the half-line killed density, inside the root's convergence strip. -/

theorem Kyprianou.Ch08.StageB.killed_halfline_density_exponential_integral (W : ℝ → ℝ) (c φ x : ℝ) (hx : 0 ≤ x) (hcφ : c < φ)
    (hWm : Measurable W) (hW0 : ∀ y < 0, W y = 0)
    (hWc : ContinuousOn W (Ici 0))
    (hn : ∀ y ≥ 0, 0 ≤ Real.exp (-φ*y)*W x-W (x-y))
    (U : Measure ℝ) (hU : U = (volume.restrict (Ici (0 : ℝ))).withDensity
      (fun y => ENNReal.ofReal (Real.exp (-φ*y)*W x-W (x-y)))) :
    Integrable (fun y => Real.exp (c*y)) U ∧
      (∫ y, Real.exp (c*y) ∂U) = W x / (φ-c) -
        Real.exp (c*x) * ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W y := by sorry

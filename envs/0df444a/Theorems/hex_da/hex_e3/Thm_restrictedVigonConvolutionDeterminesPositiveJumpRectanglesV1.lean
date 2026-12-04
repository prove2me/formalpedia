-- Prove2me | Theorems.hex_da.hex_e3.Thm_restrictedVigonConvolutionDeterminesPositiveJumpRectanglesV1
-- name    : restrictedVigonConvolutionDeterminesPositiveJumpRectanglesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:18:33.291392+00:00
-- url     : https://prove2.me/theorems/dae3ede6-6a77-588a-9c34-1e7bad69e767
-- title:
--   A shared restricted renewal kernel identifies mixed positive ladder jumps
-- statement:
--   For any fixed measurable chronological-age set, if the selected ladder-jump tails and the original jump tails shifted by the descending renewal height yield the same strict upcrossing integrals, the two shifted jump measures agree on all Borel sets of positive heights.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5(i); Doney and Kyprianou (2006), Corollary 6

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Theorems.hex_2a.hex_77.Thm_vigonTailFromCommonRenewalOvershootKernelV1
open Set MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem restrictedVigonConvolutionDeterminesPositiveJumpRectanglesV1
    (U : Measure ℝ) (Uh nuAsc : Measure (NNReal × ℝ))
    (nu : Measure ℝ) [SigmaFinite nu]
    (At : Set NNReal) (ht : MeasurableSet At)
    (hMass : ∀ x > (0:ℝ), U (Icc 0 x) ≠ 0 ∧ U (Icc 0 x) ≠ ⊤)
    (hFin : ∀ d > (0:ℝ), nuAsc {p | p.1 ∈ At ∧ d < p.2} < ⊤)
    (hCommon : ∀ x y : ℝ, 0 < x → 0 < y →
      (∫⁻ h in Icc 0 x, nuAsc {p | p.1 ∈ At ∧ y+x-h < p.2} ∂U) =
        ∫⁻ h in Icc 0 x, ∫⁻ p : NNReal × ℝ in {p | p.1 ∈ At ∧ 0 ≤ p.2},
          nu (Ioi (y+x-h+p.2)) ∂Uh ∂U) :
    ∀ Ah : Set ℝ, MeasurableSet Ah → Ah ⊆ Ioi 0 →
      nuAsc {p | p.1 ∈ At ∧ p.2 ∈ Ah} =
        ∫⁻ p : NNReal × ℝ in {p | p.1 ∈ At ∧ 0 ≤ p.2},
          nu {z : ℝ | z-p.2 ∈ Ah} ∂Uh := by sorry

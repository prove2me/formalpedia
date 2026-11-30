-- Prove2me | Theorems.hex_b2.hex_d9.Thm_Kyprianou_Ch05_jumpKernelBoundByTruncatedLevyV1
-- name    : Kyprianou.Ch05.jumpKernelBoundByTruncatedLevyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:07:01.812927+00:00
-- url     : https://prove2.me/theorems/b2d9c529-cf86-5a3d-817f-98fa94734ce4
-- title:
--   jumpKernelBoundByTruncatedLevyV1
-- statement:
--   Tonelli reverses the jump-size and pre-jump-position integrals. For a fixed positive jump z, the possible pre-jump positions lie in an interval of length min(x,z). Domination of the potential by c times Lebesgue measure bounds the jump kernel.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), near-zero creeping

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Classical
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.jumpKernelBoundByTruncatedLevyV1
    (U Pi : Measure ℝ) [SigmaFinite U] [SigmaFinite Pi]
    (c : ENNReal) (hc : c ≠ ⊤)
    (hU : U ≤ c • (volume : Measure ℝ)) (hPi : Pi (Iic 0) = 0)
    (x : ℝ) (hx : 0 < x) :
    jumpPotentialKernel U Pi x (Ioi 0) (Icc 0 x) ≤
      c * ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min x z) ∂Pi := by sorry

-- Prove2me | Theorems.hex_9e.hex_99.Thm_Kyprianou_Ch08_StageB_positive_right_derivative_strict_increment
-- name    : Kyprianou.Ch08.StageB.positive_right_derivative_strict_increment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:59:42.113878+00:00
-- url     : https://prove2.me/theorems/9e99e461-c1af-5002-a12f-296b02de1ca3
-- title:
--   Positive right derivative implies every positive monotone increment is strict
-- statement:
--   A nondecreasing function to the right of a point with a positive right derivative is strictly above its value at that point after any strictly positive increment.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.positive_right_derivative_strict_increment (W : ℝ → ℝ) (a s : ℝ) (hs : 0 < s)
    (hM : MonotoneOn W (Ici a)) (hD : HasDerivWithinAt W s (Ici a) a) :
    ∀ d : ℝ, 0 < d → W a < W (a+d) := by sorry

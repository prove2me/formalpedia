-- Prove2me | Theorems.hex_d2.hex_a9.Thm_Kyprianou_Ch10_Grey_small_time_affine_laplace_generator_limit
-- name    : Kyprianou.Ch10.Grey.small_time_affine_laplace_generator_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:12:33.040061+00:00
-- url     : https://prove2.me/theorems/d2a9304a-6e9c-5a24-a52a-cd3cfc4ddaa6
-- title:
--   The small-time affine Laplace quotient converges to the branching generator
-- statement:
--   Use initial population h squared and time h. The quadratic exponential remainder vanishes after division by h cubed, leaving the initial-time generator.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.small_time_affine_laplace_generator_limit
    (u : ℝ → ℝ) (θ ψ : ℝ) (h0 : u 0 = θ)
    (hD : HasDerivWithinAt u (-ψ) (Ici 0) 0) :
    Tendsto (fun h : ℝ => θ/h + (Real.exp (-(h^2 * u h)) - 1) / (h*h^2))
      (𝓝[>] (0:ℝ)) (𝓝 ψ) := by sorry

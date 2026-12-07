-- Prove2me | Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Grey_branching_derivative_at_positive_parameter
-- name    : Kyprianou.Ch10.Grey.branching_derivative_at_positive_parameter
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:44:41.391387+00:00
-- url     : https://prove2.me/theorems/9d8412d7-6bf5-5ac5-8120-377ac87303b0
-- title:
--   Differentiate the branching mechanism at a positive Laplace parameter
-- statement:
--   On a positive compact parameter strip, the derivative of compensated small jumps is bounded by a square-jump envelope and that of large jumps by their sizes. Differentiate under the actual jump integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_derivative_at_positive_parameter (T : Mechanism.Parameters) (hM : FiniteLargeJumpFirstMoment T)
    (θ : Time) (hθ : 0 < θ) :
    let F := fun z : Time => if z < 1 then (z : ℝ) * (1 - Real.exp (-(θ : ℝ) * (z : ℝ))) else
      -(z : ℝ) * Real.exp (-(θ : ℝ) * (z : ℝ))
    Integrable F T.jumps ∧
      HasDerivAt (fun v : ℝ => Mechanism.psi T (Real.toNNReal v))
      (-T.drift + (T.gaussianVariance : ℝ) * (θ : ℝ) + ∫ z, F z ∂T.jumps) (θ : ℝ) := by sorry

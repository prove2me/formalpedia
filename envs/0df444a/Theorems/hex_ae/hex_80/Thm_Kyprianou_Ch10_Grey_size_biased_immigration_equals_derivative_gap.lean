-- Prove2me | Theorems.hex_ae.hex_80.Thm_Kyprianou_Ch10_Grey_size_biased_immigration_equals_derivative_gap
-- name    : Kyprianou.Ch10.Grey.size_biased_immigration_equals_derivative_gap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:50:39.548495+00:00
-- url     : https://prove2.me/theorems/ae806a23-8302-5d17-9d2c-2d7245df373f
-- title:
--   The size-biased immigration exponent is the branching derivative gap
-- statement:
--   Subtract the finite origin slope from the positive-parameter derivative. The surviving Gaussian drift and nonnegative size-weighted jump kernel are exactly the immigration exponent.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (sizeBiasedImmigration)

theorem Kyprianou.Ch10.Grey.size_biased_immigration_equals_derivative_gap (T : Mechanism.Parameters) (ρ : ℝ)
    (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (θ : Time) (hθ : 0 < θ) :
    sizeBiasedImmigration T θ = ENNReal.ofReal
      (deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ) - ρ) := by sorry

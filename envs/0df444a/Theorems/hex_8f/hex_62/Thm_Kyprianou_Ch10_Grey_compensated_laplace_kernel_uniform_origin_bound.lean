-- Prove2me | Theorems.hex_8f.hex_62.Thm_Kyprianou_Ch10_Grey_compensated_laplace_kernel_uniform_origin_bound
-- name    : Kyprianou.Ch10.Grey.compensated_laplace_kernel_uniform_origin_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:43:53.381035+00:00
-- url     : https://prove2.me/theorems/8f6205cb-aff3-5555-b89e-9e97303bfa04
-- title:
--   A single bound controls the compensated Laplace kernel as the parameter tends to zero
-- statement:
--   Use a quadratic exponential remainder on small jumps and a uniformly positive weight for larger jumps.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.compensated_laplace_kernel_uniform_origin_bound
    (q x : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hx : 0 < x) :
    |(Real.exp (-(q*x)) - 1 + q * (1-Real.exp (-x))) / (1-Real.exp (-x))^2| ≤
      8 + 2/(1-Real.exp (-1))^2 := by sorry

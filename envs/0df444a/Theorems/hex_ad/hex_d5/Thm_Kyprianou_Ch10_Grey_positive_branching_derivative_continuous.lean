-- Prove2me | Theorems.hex_ad.hex_d5.Thm_Kyprianou_Ch10_Grey_positive_branching_derivative_continuous
-- name    : Kyprianou.Ch10.Grey.positive_branching_derivative_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:54:53.582681+00:00
-- url     : https://prove2.me/theorems/add53de8-eb1e-5071-b15c-7c588dfd72e0
-- title:
--   The branching derivative is continuous at all positive parameters
-- statement:
--   The differentiated jumps have a common integrable envelope on compact positive parameter intervals. Dominated convergence gives continuity of the integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.positive_branching_derivative_continuous (T : Mechanism.Parameters) (hM : FiniteLargeJumpFirstMoment T) :
    ContinuousOn (deriv (fun v : ℝ => Mechanism.psi T v.toNNReal)) (Ioi 0) := by sorry

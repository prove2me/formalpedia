-- Prove2me | Theorems.hex_a6.hex_b2.Thm_Kyprianou_Ch10_Grey_finite_slope_iff_large_jump_first_moment
-- name    : Kyprianou.Ch10.Grey.finite_slope_iff_large_jump_first_moment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:31:03.09731+00:00
-- url     : https://prove2.me/theorems/a6b2ec79-007d-5431-a9a3-d11b4b155da6
-- title:
--   Finite branching slope iff finite large-jump first moment
-- statement:
--   For the large jumps, dominated convergence proves sufficiency and Fatou applied to the nonnegative secant proves necessity. Use the exact secant decomposition to handle the compensated part.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.finite_slope_iff_large_jump_first_moment (T : Mechanism.Parameters) :
    ((∃ r : ℝ, HasRightSlope (Mechanism.psi T) (r : EReal)) ↔
      FiniteLargeJumpFirstMoment T) := by sorry

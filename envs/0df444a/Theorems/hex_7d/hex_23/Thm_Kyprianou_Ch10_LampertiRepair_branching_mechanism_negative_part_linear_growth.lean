-- Prove2me | Theorems.hex_7d.hex_23.Thm_Kyprianou_Ch10_LampertiRepair_branching_mechanism_negative_part_linear_growth
-- name    : Kyprianou.Ch10.LampertiRepair.branching_mechanism_negative_part_linear_growth
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:42:07.579222+00:00
-- url     : https://prove2.me/theorems/7d23dba7-4ac1-52ed-a972-61ed54af044b
-- title:
--   The negative of the branching mechanism has a linear upper bound
-- statement:
--   The compensated small-jump term and the Gaussian term are nonnegative. Large jumps contribute no less than minus their finite intensity, leaving only constant and linear terms.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.branching_mechanism_negative_part_linear_growth (T : Mechanism.Parameters) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Time, -Mechanism.psi T q ≤ C * (1 + (q : ℝ)) := by sorry

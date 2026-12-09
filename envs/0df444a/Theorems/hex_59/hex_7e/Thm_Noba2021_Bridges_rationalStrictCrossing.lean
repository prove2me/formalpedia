-- Prove2me | Theorems.hex_59.hex_7e.Thm_Noba2021_Bridges_rationalStrictCrossing
-- name    : Noba2021.Bridges.rationalStrictCrossing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:59:39.670458+00:00
-- url     : https://prove2.me/theorems/597ea9df-995e-53f9-94c6-8210cd85b61a
-- title:
--   Strict crossing has rational witness
-- statement:
--   Use right continuity to choose a rational witness before any larger time.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.rationalStrictCrossing (Y : ℝ≥0 → ℝ) (a : ℝ) (r : WithTop ℝ≥0)
    (hR : ∀ t, ContinuousWithinAt Y (Ici t) t) :
    firstAbove (fun t (_ : Unit) => Y t) a () < r ↔
      ∃ q : ℚ, 0 < Real.toNNReal q ∧ (Real.toNNReal q : WithTop ℝ≥0) < r ∧
        a < Y (Real.toNNReal q) := by sorry

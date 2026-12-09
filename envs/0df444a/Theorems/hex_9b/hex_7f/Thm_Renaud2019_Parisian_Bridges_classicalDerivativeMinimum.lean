-- Prove2me | Theorems.hex_9b.hex_7f.Thm_Renaud2019_Parisian_Bridges_classicalDerivativeMinimum
-- name    : Renaud2019.Parisian.Bridges.classicalDerivativeMinimum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:56:23.183005+00:00
-- url     : https://prove2.me/theorems/9b7f0e03-e04a-5c29-a11a-ea65535a0169
-- title:
--   Greatest classical scale derivative minimizer
-- statement:
--   Use compactness to find the last positive minimizer when there is one, or take the right derivative liminf at zero otherwise. Convex secants give strict increase to its right.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e3.hex_01.Thm_AvramDividend_Classical_positive_minimum_or_right_liminf_of_tendsto_atTop
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Semicontinuity.Basic

open Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.classicalDerivativeMinimum (W : ℝ → ℝ)
    (hC : ContinuousOn (deriv W) (Ioi 0))
    (hCv : ConvexOn ℝ (Ioi 0) (deriv W))
    (hTop : Tendsto (deriv W) atTop atTop) :
    IsGreatest (classicalMinimisers W) (classicalBarrier W) ∧
      StrictMonoOn (deriv W) (Ioi (classicalBarrier W)) := by sorry

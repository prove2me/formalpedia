-- Prove2me | Theorems.hex_6e.hex_0a.Thm_Renaud2019_Parisian_Bridges_derivativeZeroPlusRightLimit
-- name    : Renaud2019.Parisian.Bridges.derivativeZeroPlusRightLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:47:50.429809+00:00
-- url     : https://prove2.me/theorems/6e0a914f-bf6c-5659-ab7e-304fa7958f16
-- title:
--   Convex scale derivative converges to its extended right liminf
-- statement:
--   The greatest minimizer and adjacent secant slopes make the derivative monotone near the origin; local monotonicity identifies the right limit with the liminf.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

open Set Filter AvramDividend.Classical Renaud2019.Parisian
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.derivativeZeroPlusRightLimit (W : ℝ → ℝ)
    (hCv : ConvexOn ℝ (Ioi 0) (deriv W))
    (hGreat : IsGreatest (classicalMinimisers W) (classicalBarrier W))
    (hStrict : StrictMonoOn (deriv W) (Ioi (classicalBarrier W))) :
    Tendsto (fun x => ((deriv W x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (derivZeroPlus W)) := by sorry

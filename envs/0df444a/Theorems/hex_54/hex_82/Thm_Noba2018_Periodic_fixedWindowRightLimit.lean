-- Prove2me | Theorems.hex_54.hex_82.Thm_Noba2018_Periodic_fixedWindowRightLimit
-- name    : Noba2018.Periodic.fixedWindowRightLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:55:50.859477+00:00
-- url     : https://prove2.me/theorems/548288bd-12f2-5882-9a6a-63e996c762fa
-- title:
--   fixed Window Right Limit
-- statement:
--   fixed Window Right Limit for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Continuity from the right of a fixed convolution window, including the
boundary where the shifted scale argument reaches zero. -/

theorem Noba2018.Periodic.fixedWindowRightLimit (V D : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hV : Measurable V) (hD : Measurable D)
    (hVc : ContinuousOn V (Ici 0)) (hI : IntervalIntegrable D volume 0 b) :
    Tendsto (fun y => ∫ u in (0 : ℝ)..b,V (y-u)*D u) (𝓝[>] b)
      (𝓝 (∫ u in (0 : ℝ)..b,V (b-u)*D u)) := by sorry

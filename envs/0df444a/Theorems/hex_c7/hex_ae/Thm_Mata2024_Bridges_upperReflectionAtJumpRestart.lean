-- Prove2me | Theorems.hex_c7.hex_ae.Thm_Mata2024_Bridges_upperReflectionAtJumpRestart
-- name    : Mata2024.Bridges.upperReflectionAtJumpRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:22:48.435431+00:00
-- url     : https://prove2.me/theorems/c7aeff68-b7a6-5fe7-a5b2-997591c91637
-- title:
--   UpperReflectionAtJumpRestart
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.upperReflectionAtJumpRestart (Y X : ℝ≥0→ℝ) (hY : IsCadlag Y) (hX : IsCadlag X)
    (s : ℝ≥0) (hs : 0<s) (hCont : ContinuousWithinAt Y (Iio s) s)
    (hBefore : ∀ t<s,X t=Y t) (b x z : ℝ) (hAt : X s=Y s+z) :
    let U (v : ℝ) (p : ℝ≥0→ℝ) (t : ℝ≥0) :=
      b-(max (b-v) (LevyExtrema.SBA.runSup p t)-p t)
    let w := min b (U x Y s+z)
    (∀ t<s,U x X t=U x Y t) ∧ U x X s=w ∧
      ∀ t,U x X (s+t)=U w (fun u => X (s+u)-X s) t := by sorry

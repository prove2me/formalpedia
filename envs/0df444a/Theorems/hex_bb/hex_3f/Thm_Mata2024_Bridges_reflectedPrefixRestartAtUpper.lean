-- Prove2me | Theorems.hex_bb.hex_3f.Thm_Mata2024_Bridges_reflectedPrefixRestartAtUpper
-- name    : Mata2024.Bridges.reflectedPrefixRestartAtUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:40:35.569295+00:00
-- url     : https://prove2.me/theorems/bb3f19eb-1431-5202-a0d2-99e4b67dd9a2
-- title:
--   ReflectedPrefixRestartAtUpper
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Theorems.hex_eb.hex_41.Thm_Noba2021_Bridges_runningSupRestartAtRecord
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.reflectedPrefixRestartAtUpper (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0 = 0)
    (b x : ℝ) (hb : 0 < b) (hx : x∈Icc 0 b) :
    let U := Noba2021.firstAbove (fun t (_ : Unit) => x+X t) b ()
    let Y (t : ℝ≥0) := b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
    (∀ t : ℝ≥0, (t:WithTop ℝ≥0)<U → Y t=x+X t) ∧
    ∀ s : ℝ≥0, U=(s:WithTop ℝ≥0) →
      let Xs (t : ℝ≥0) := X (s+t)-X s
      ∀ t : ℝ≥0, Y (s+t)=b-(LevyExtrema.SBA.runSup Xs t-Xs t) := by sorry

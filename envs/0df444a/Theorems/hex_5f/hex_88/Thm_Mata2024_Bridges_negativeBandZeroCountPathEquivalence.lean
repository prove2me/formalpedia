-- Prove2me | Theorems.hex_5f.hex_88.Thm_Mata2024_Bridges_negativeBandZeroCountPathEquivalence
-- name    : Mata2024.Bridges.negativeBandZeroCountPathEquivalence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:24:55.432631+00:00
-- url     : https://prove2.me/theorems/5f88b2a0-89a6-5902-bef0-5ee2d02fa0fb
-- title:
--   Negative Band Zero Count Path Equivalence
-- statement:
--   Negative Band Zero Count Path Equivalence. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch04
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.negativeBandZeroCountPathEquivalence (X : ℝ≥0→ℝ) (hX : IsCadlag X) (T : ℝ≥0) (a : ℝ) (ha : a<0) :
    pathJumpMeasure (fun t (_ : Unit) => X t) (fun t (_ : Unit) => leftLim X t) ()
      (Ioc (0:ℝ) (T:ℝ) ×ˢ Iic a) = 0 ↔
      ∀ t ∈ Ioc (0:ℝ≥0) T, a < X t-leftLim X t := by sorry

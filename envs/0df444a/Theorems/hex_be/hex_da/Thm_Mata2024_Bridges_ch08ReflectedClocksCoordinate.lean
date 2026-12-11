-- Prove2me | Theorems.hex_be.hex_da.Thm_Mata2024_Bridges_ch08ReflectedClocksCoordinate
-- name    : Mata2024.Bridges.ch08ReflectedClocksCoordinate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:26:29.94394+00:00
-- url     : https://prove2.me/theorems/bedafaa4-e865-54a9-9258-389118018e9c
-- title:
--   Ch08ReflectedClocksCoordinate
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.ch08ReflectedClocksCoordinate {Ω : Type} (X : ℝ≥0→Ω→ℝ) (b x : ℝ) (hx : x∈Icc 0 b)
    (h0 : ∀ ω,X 0 ω=0) :
    let U (Y : ℝ≥0→Ω→ℝ) (t : ℝ≥0) (ω : Ω) :=
      b-(max (b-x) (LevyExtrema.SBA.runSup (fun s => Y s ω) t)-Y t ω)
    let NX (t : ℝ≥0) (ω : Ω) := -X t ω
    (∀ t ω,U X t ω=b-reflectAtSup X (b-x) t ω) ∧
    (∀ t ω,U NX t ω=b-reflectAtInf X (b-x) t ω) ∧
    strictBelow (U X) 0=reflectedSupExit X (b-x) b ∧
    strictBelow (U NX) 0=reflectedInfExit X (b-x) b := by sorry

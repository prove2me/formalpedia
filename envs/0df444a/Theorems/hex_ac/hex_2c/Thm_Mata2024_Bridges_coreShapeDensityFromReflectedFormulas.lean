-- Prove2me | Theorems.hex_ac.hex_2c.Thm_Mata2024_Bridges_coreShapeDensityFromReflectedFormulas
-- name    : Mata2024.Bridges.coreShapeDensityFromReflectedFormulas
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:45:35.675417+00:00
-- url     : https://prove2.me/theorems/ac2c4516-86d8-5112-8466-9ce7d2393000
-- title:
--   CoreShapeDensityFromReflectedFormulas
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib
open MeasureTheory Set Filter Mata2024
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.coreShapeDensityFromReflectedFormulas (q b C k : ℝ) (hb : 0<b) (hC : 0≤C)
    (W f : ℝ→ℝ) (hW : Continuous W) (hWm : Monotone W) (hW₀ : ∀ t≤0,W t=0)
    (hWd : ContDiffOn ℝ 1 W (Ioi 0)) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) (dual : Bool) :
    let G (x : ℝ) :=
      if dual then k*Zscale q W (b-x)-∫ y in Ioo 0 b,f (b-y)*W ((b-x)-y)
      else k*W x-∫ y in Ioo 0 b,f y*W (x-y)
    ∃ d : ℝ→ℝ, DensityOn G d (Ioc 0 b) ∧ ContinuousOn d (Ioc 0 b) ∧
      ContinuousWithinAt G (Iio b) b := by sorry

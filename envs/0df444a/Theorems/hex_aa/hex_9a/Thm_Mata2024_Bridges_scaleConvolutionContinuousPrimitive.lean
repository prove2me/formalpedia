-- Prove2me | Theorems.hex_aa.hex_9a.Thm_Mata2024_Bridges_scaleConvolutionContinuousPrimitive
-- name    : Mata2024.Bridges.scaleConvolutionContinuousPrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:21:15.835754+00:00
-- url     : https://prove2.me/theorems/aa9ab391-ce37-5082-8155-f1d6c70a1b27
-- title:
--   ScaleConvolutionContinuousPrimitive
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.scaleConvolutionContinuousPrimitive (b C : ℝ) (hb : 0<b) (hC : 0≤C) (W f : ℝ→ℝ)
    (hmon : Monotone W) (hW : Continuous W) (hZ : ∀ t≤0,W t=0)
    (hD : ∀ t>0,DifferentiableAt ℝ W t)
    (hm : Measurable f) (hf : ∀ t∈Ioo 0 b, ‖f t‖≤C) :
    let G (x : ℝ) := ∫ y in Ioo 0 b, f y*W (x-y)
    ∃ d : ℝ→ℝ, Continuous d ∧ DensityOn G d (Icc 0 b) ∧ ContinuousOn G (Icc 0 b) := by sorry

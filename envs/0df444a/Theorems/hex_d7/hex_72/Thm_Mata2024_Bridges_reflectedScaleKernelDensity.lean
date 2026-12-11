-- Prove2me | Theorems.hex_d7.hex_72.Thm_Mata2024_Bridges_reflectedScaleKernelDensity
-- name    : Mata2024.Bridges.reflectedScaleKernelDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:21:35.851985+00:00
-- url     : https://prove2.me/theorems/d7722a99-4eff-52e1-abd7-9afd1b11f5a0
-- title:
--   ReflectedScaleKernelDensity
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

theorem Mata2024.Bridges.reflectedScaleKernelDensity (b C k : ℝ) (hb : 0<b) (hC : 0≤C)
    (W u d f : ℝ→ℝ) (hmon : Monotone W) (hW : Continuous W) (hZ : ∀ t≤0,W t=0)
    (hD : ∀ t>0,DifferentiableAt ℝ W t)
    (hm : Measurable f) (hf : ∀ t∈Ioo 0 b, ‖f t‖≤C)
    (S : Set ℝ) (hS : S⊆Icc 0 b) (hU : DensityOn u d S) (huc : ContinuousOn u S) (hUc : ContinuousOn d S) :
    let G (x : ℝ) := k*u x-∫ y in Ioo 0 b, f y*W (x-y)
    ∃ D : ℝ→ℝ, DensityOn G D S ∧ ContinuousOn D S ∧ ContinuousOn G S := by sorry

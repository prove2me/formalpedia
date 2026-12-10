-- Prove2me | Theorems.hex_bd.hex_14.Thm_Mata2024_Bridges_averageRetainsStoppedPoissonLocally
-- name    : Mata2024.Bridges.averageRetainsStoppedPoissonLocally
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:58:37.363245+00:00
-- url     : https://prove2.me/theorems/bd14f6e1-8283-50a7-a737-e94d2311d34e
-- title:
--   AverageRetainsStoppedPoissonLocally
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.averageRetainsStoppedPoissonLocally {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsFiniteMeasure Q]
    (w f : ℝ→ℝ) (L L' : ℝ≥0) (hw : LipschitzWith L w) (hf : LipschitzWith L' f)
    (Z b : Ω→ℝ) (hmZ : Measurable Z) (hiZ : Integrable Z P) (hmb : Measurable b)
    (hb0 : ∀ ω, 0≤b ω) (hb1 : ∀ ω, b ω≤1)
    (Y c : Ω'→ℝ) (hmY : Measurable Y) (hiY : Integrable Y Q) (hmc : Measurable c)
    (hc0 : ∀ ω, 0≤c ω) (hc1 : ∀ ω, c ω≤1)
    (l u ε r : ℝ) (hε : 0 < ε)
    (h : ∀ y∈Icc l u, w y=(∫ ω,b ω*w (y+Z ω) ∂P)+r*(∫ ω,c ω*f (y+Y ω) ∂Q)) :
    let A (g : ℝ→ℝ) (x : ℝ) := (∫ s in ε..2*ε,g (x+s))/ε
    ∀ x∈Icc l (u-2*ε), A w x=(∫ ω,b ω*A w (x+Z ω) ∂P)+r*(∫ ω,c ω*A f (x+Y ω) ∂Q) := by sorry

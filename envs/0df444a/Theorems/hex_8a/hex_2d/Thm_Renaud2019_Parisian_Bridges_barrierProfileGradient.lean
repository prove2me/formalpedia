-- Prove2me | Theorems.hex_8a.hex_2d.Thm_Renaud2019_Parisian_Bridges_barrierProfileGradient
-- name    : Renaud2019.Parisian.Bridges.barrierProfileGradient
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:54:00.578745+00:00
-- url     : https://prove2.me/theorems/8a2d8133-7a8e-5fac-88be-c7c0cf684ebf
-- title:
--   Candidate barrier slope is at least one
-- statement:
--   Below the barrier, divide the positive score by its minimum; above it the affine slope is one, with matching derivatives at the barrier.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.barrierProfileGradient {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hgb : 0 < parisianDeriv L p q W b)
    (hmin : ∀ t ≥ 0, parisianDeriv L p q W b ≤ parisianDeriv L p q W t)
    (hZ : ∀ t > 0, HasDerivAt (parisianScale L p q W) (parisianDeriv L p q W t) t)
    (x : ℝ) (hx : 0 < x) : 1 ≤ deriv (barrierProfile L p q W b) x := by sorry

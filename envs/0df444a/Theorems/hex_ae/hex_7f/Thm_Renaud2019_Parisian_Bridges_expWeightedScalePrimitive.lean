-- Prove2me | Theorems.hex_ae.hex_7f.Thm_Renaud2019_Parisian_Bridges_expWeightedScalePrimitive
-- name    : Renaud2019.Parisian.Bridges.expWeightedScalePrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:59:00.839323+00:00
-- url     : https://prove2.me/theorems/ae7fbd86-6517-59ff-81dd-91ff9ebcbabc
-- title:
--   Parisian scale from an exponentially weighted primitive
-- statement:
--   Integration by parts expresses the Parisian scale on the whole line in terms of the first ordinary scale primitive and its causal exponential convolution.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.expWeightedScalePrimitive {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ)
    (hW : IsScaleFunction L q W) (hroot : L.ψ (phi L (p+q)) = p+q) :
    let θ := phi L (p+q)
    let U := Noba2018.Periodic.Wbar W
    let C (x : ℝ) := ∫ u in Ioo (0 : ℝ) x, Real.exp (θ*u) * U (x-u)
    ∀ x : ℝ, parisianScale L p q W x = Real.exp (θ*x)-p*(U x+θ*C x) := by sorry

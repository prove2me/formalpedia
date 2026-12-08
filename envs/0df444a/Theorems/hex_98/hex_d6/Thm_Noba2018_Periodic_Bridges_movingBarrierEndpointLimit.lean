-- Prove2me | Theorems.hex_98.hex_d6.Thm_Noba2018_Periodic_Bridges_movingBarrierEndpointLimit
-- name    : Noba2018.Periodic.Bridges.movingBarrierEndpointLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T21:05:37.995599+00:00
-- url     : https://prove2.me/theorems/98d6797f-c663-51f7-8e68-5fd058560c08
-- title:
--   MovingBarrierEndpointLimit
-- statement:
--   Use exact centered exponential-clock moments and a moving-endpoint bound for the high-rate limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_29.hex_e3.Thm_Noba2018_Periodic_Bridges_resolventLimitAlgebra
import Theorems.hex_37.hex_74.Thm_Noba2018_Periodic_Bridges_actualClockKernelMoments
import Theorems.hex_46.hex_78.Thm_Noba2018_Periodic_Bridges_killedClockShiftedScaleCenteredUniformLimit
import Theorems.hex_46.hex_64.Thm_Noba2018_Periodic_Bridges_killedClockIncrementUniformLimit
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.movingBarrierEndpointLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (V : ℝ → ℝ → ℝ) (hV : ∀ r > 0, IsScaleFunction L (q+r) (V r))
    (b : ℝ → ℝ) (x : ℝ) (hx : 0 < x)
    (hb : Tendsto b atTop (𝓝 x)) (hbx : ∀ᶠ r in atTop, b r ∈ Icc 0 x) :
    let A (r : ℝ) := W x+r*Noba2018.Periodic.convolution W (V r) (b r) x-r*W (b r)*Wbar (V r) (x-b r)-V r (x-b r)*g L q r W (b r)/phi L (q+r)
    let B (r : ℝ) := r*(V r (x-b r)/(phi L (q+r))^2-Wdouble (V r) (x-b r))
    Tendsto A atTop (𝓝 (W x)) ∧ Tendsto B atTop (𝓝 0) := by sorry

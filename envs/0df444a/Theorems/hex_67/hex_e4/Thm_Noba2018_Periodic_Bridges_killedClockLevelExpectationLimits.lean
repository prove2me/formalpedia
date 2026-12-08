-- Prove2me | Theorems.hex_67.hex_e4.Thm_Noba2018_Periodic_Bridges_killedClockLevelExpectationLimits
-- name    : Noba2018.Periodic.Bridges.killedClockLevelExpectationLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:59:48.66972+00:00
-- url     : https://prove2.me/theorems/67e463c6-e41c-5545-8833-915de66bbce9
-- title:
--   Killed Clock Level Expectation Limits
-- statement:
--   Control the actual killed reserve law at exponential waiting times.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_20.hex_ad.Thm_Noba2018_Periodic_Bridges_killedClockMeasurableSupport
import Theorems.hex_aa.hex_49.Thm_Noba2018_Periodic_Bridges_killedSurvivalGeometry
import Theorems.hex_da.hex_8c.Thm_Noba2018_Periodic_Bridges_discountedKilledClockMassModel
import Theorems.hex_46.hex_64.Thm_Noba2018_Periodic_Bridges_killedClockIncrementUniformLimit
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.killedClockLevelExpectationLimits {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) :
    let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
    let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
    let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    let B (r y : ℝ) := ∫ w, y+X w ∂M r y
    (∀ a b : ℝ, 0 < a → a ≤ b →
      ∀ ε > 0, ∀ᶠ r in atTop, ∀ y ∈ Icc a b, |B r y-y| < ε) ∧
      ∀ y ≥ 0, Tendsto (fun r => B r y) atTop (𝓝 y) := by sorry

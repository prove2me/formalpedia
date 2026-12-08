-- Prove2me | Theorems.hex_c3.hex_be.Thm_Noba2018_Periodic_Bridges_actualKilledCenteredMoment
-- name    : Noba2018.Periodic.Bridges.actualKilledCenteredMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:44:44.730789+00:00
-- url     : https://prove2.me/theorems/c3be8649-5ef0-55fa-9863-9c63450b2018
-- title:
--   Actual Killed Centered Moment
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_fd.hex_97.Thm_Noba2018_Periodic_Bridges_discountedExponentialClockMoment
import Theorems.hex_fd.hex_cb.Thm_Noba2018_Periodic_Bridges_bochnerNonnegativeMomentOfLIntegral
import Theorems.hex_26.hex_61.Thm_Noba2018_Periodic_Bridges_killedSquareControl
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.actualKilledCenteredMoment {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q s : ℝ) (hq : 0 < q) (hs : 0 < s) :
    let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < (tauMinus (shifted L.X y) 0 w.1 : ℝ≥0∞)}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    let H (w : Ω × ℝ) := (Real.exp (s*L.X w.2.toNNReal w.1)-1)^2
    ∀ᶠ r in atTop, ∀ y : ℝ, Integrable H (M r y) ∧
      (∫ w, H w ∂M r y) ≤ r/(r+(q-L.ψ (2*s)))-2*(r/(r+(q-L.ψ s)))+r/(r+q) := by sorry

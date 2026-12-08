-- Prove2me | Theorems.hex_da.hex_8c.Thm_Noba2018_Periodic_Bridges_discountedKilledClockMassModel
-- name    : Noba2018.Periodic.Bridges.discountedKilledClockMassModel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:50:45.556152+00:00
-- url     : https://prove2.me/theorems/da8c062d-45a2-562b-8a11-dcda6b9f74a1
-- title:
--   Discounted Killed Clock Mass Model
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_fc.hex_55.Thm_Noba2018_Periodic_Bridges_survivalProbabilityAtOrigin
import Theorems.hex_cf.hex_a9.Thm_Noba2018_Periodic_Bridges_killedMassUniformSandwich
import Theorems.hex_11.hex_db.Thm_Noba2018_Periodic_Bridges_killedMassRectangle
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discountedKilledClockMassModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τ : ℝ → Ω → ℝ≥0∞)
    (hτ : ∀ y, Measurable (τ y)) (hMon : ∀ w, Monotone (fun y => τ y w))
    (q a : ℝ) (hq : 0 ≤ q) (ha : ∀ᵐ w ∂P, 0 < τ a w) :
    let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    (∀ r > 0, ∀ y : ℝ, M r y univ ≤ 1) ∧
    (∀ r > 0, Monotone (fun y => (M r y).real univ)) ∧
      ∀ ε > 0, ∀ᶠ r in atTop, ∀ y ≥ a, |(M r y).real univ-1| < ε := by sorry

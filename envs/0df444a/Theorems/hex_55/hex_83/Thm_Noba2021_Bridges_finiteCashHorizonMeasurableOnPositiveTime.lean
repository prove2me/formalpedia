-- Prove2me | Theorems.hex_55.hex_83.Thm_Noba2021_Bridges_finiteCashHorizonMeasurableOnPositiveTime
-- name    : Noba2021.Bridges.finiteCashHorizonMeasurableOnPositiveTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:34:10.975622+00:00
-- url     : https://prove2.me/theorems/55837069-db89-513a-94a0-73a91de3dbc1
-- title:
--   Finite positive-time Stieltjes cash is a measurable expectation
-- statement:
--   Use the exact lower half-line cash theorem and the nonnegative-time support of the cash measure.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_f4.hex_13.Thm_Noba2021_Bridges_cashHorizonMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteCashHorizonMeasurableOnPositiveTime {Ω : Type} [MeasurableSpace Ω] (A : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hm : ∀ t, Measurable (A t))
    (hreg : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (hSupport : ∀ᵐ ω ∂P,pathMeasure (fun t => A t ω) (Ici (0:ℝ))ᶜ=0)
    (T q : ℝ) :
    AEMeasurable (fun ω => ∫⁻ s in Icc (0:ℝ) T,ENNReal.ofReal (Real.exp (-q*s))
      ∂pathMeasure (fun t => A t ω)) P := by sorry

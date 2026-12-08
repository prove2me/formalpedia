-- Prove2me | Theorems.hex_ba.hex_6f.Thm_Noba2018_Periodic_expDiscountMoment
-- name    : Noba2018.Periodic.expDiscountMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:41.27255+00:00
-- url     : https://prove2.me/theorems/ba6f39f1-aeac-5172-a094-37995fcc1eb6
-- title:
--   Discounted mass of an exponential waiting time
-- statement:
--   An independent exponential wait of rate r has discounted mass r divided by q plus r at positive discount q.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.expDiscountMoment (q r : ℝ) (hq : 0 < q) (hr : 0 < r) :
    (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-q*y)) ∂expMeasure r) =
      ENNReal.ofReal (r/(q+r)) := by sorry

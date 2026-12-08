-- Prove2me | Theorems.hex_a7.hex_b5.Thm_Noba2018_Periodic_forwardWaitDiscountIntegral
-- name    : Noba2018.Periodic.forwardWaitDiscountIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:44.436156+00:00
-- url     : https://prove2.me/theorems/a7b5a775-e511-58c7-bca3-10d81fe8351b
-- title:
--   Discounted integral of future observation times
-- statement:
--   Integrating the expected discount at the next observation gives the exponential-wait mass times the discounted integral of deterministic time.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.forwardWaitDiscountIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → Ω → ℝ) (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (hLaw : ∀ t ≥ 0, HasLaw (fun ω => F t ω-t) (expMeasure r) P)
    (hMoment : (∫⁻ y, ENNReal.ofReal (Real.exp (-q*y)) ∂expMeasure r) =
      ENNReal.ofReal (r/(q+r))) :
    (∫⁻ t : ℝ, ∫⁻ ω, if 0 ≤ t then ENNReal.ofReal (Real.exp (-q*F t ω)) else 0 ∂P) =
      ENNReal.ofReal (r/(q+r)/q) := by sorry

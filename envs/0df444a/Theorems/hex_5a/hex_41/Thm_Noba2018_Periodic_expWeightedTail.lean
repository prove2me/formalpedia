-- Prove2me | Theorems.hex_5a.hex_41.Thm_Noba2018_Periodic_expWeightedTail
-- name    : Noba2018.Periodic.expWeightedTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:32:04.693475+00:00
-- url     : https://prove2.me/theorems/5a41c30e-b827-5673-b569-fcf94cbf094d
-- title:
--   exp Weighted Tail
-- statement:
--   Control the actual smooth-fit candidate and the limit as the Poisson observation rate changes.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.expWeightedTail (f : ℝ → ℝ) (θ a : ℝ) (hθ : 0 ≤ θ)
    (hf : ∀ x > a, 0 ≤ f x)
    (hm : MonotoneOn f (Ioi a))
    (hi : IntegrableOn (fun x => Real.exp (-θ*x)*f x) (Ioi a)) :
    Tendsto (fun x => Real.exp (-θ*x)*f x) atTop (𝓝 0) := by sorry

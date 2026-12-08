-- Prove2me | Theorems.hex_86.hex_72.Thm_Noba2018_Periodic_normalizedLaplaceByParts
-- name    : Noba2018.Periodic.normalizedLaplaceByParts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:31:49.208635+00:00
-- url     : https://prove2.me/theorems/867255dc-b1ac-5b0b-931e-6d7c14f25f63
-- title:
--   normalized Laplace By Parts
-- statement:
--   Control the actual smooth-fit candidate and the limit as the Poisson observation rate changes.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The exponentially weighted second derivative can be expressed in terms of its
value at the lower endpoint and a shifted Laplace transform of the third derivative. -/

theorem Noba2018.Periodic.normalizedLaplaceByParts (f df : ℝ → ℝ) (b θ : ℝ)
    (hD : ∀ y ≥ b, HasDerivAt f (df y) y)
    (hf : IntegrableOn (fun y => Real.exp (-θ*(y-b))*f y) (Ioi b))
    (hdf : IntegrableOn (fun y => Real.exp (-θ*(y-b))*df y) (Ioi b))
    (hlim : Tendsto (fun y => Real.exp (-θ*(y-b))*f y) atTop (𝓝 0)) :
    -θ*(∫ y in Ioi b, Real.exp (-θ*(y-b))*f y) =
      -(f b + ∫ y in Ioi b, Real.exp (-θ*(y-b))*df y) := by sorry

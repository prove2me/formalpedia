-- Prove2me | Theorems.hex_6b.hex_b5.Thm_Kyprianou_Ch06_observableVersionOfVanishingMeanSquareError
-- name    : Kyprianou.Ch06.observableVersionOfVanishingMeanSquareError
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:37:25.617899+00:00
-- url     : https://prove2.me/theorems/6bb5a1ad-32b8-583c-955e-0f0e43e12fa2
-- title:
--   Observable version from vanishing mean-square error and almost sure reward convergence
-- statement:
--   If a sequence of observable approximants has vanishing mean-square difference from a sequence of rewards converging almost surely to a limit, the limit has a version measurable in the observable sigma algebra.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem observableVersionOfVanishingMeanSquareError {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (G : MeasurableSpace Omega) (_hG : G ≤ m)
    (f Y : ℕ → Omega → ℝ) (g : Omega → ℝ)
    (hf : ∀ n, @Measurable Omega ℝ G inferInstance (f n))
    (hY : ∀ n, @AEStronglyMeasurable Omega ℝ _ m m (Y n) P)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun n => Y n w) atTop (nhds (g w)))
    (hSq : ∀ n, Integrable (fun w => (f n w - Y n w)^2) P)
    (hVar : Tendsto (fun n => ∫ w, (f n w-Y n w)^2 ∂P) atTop (nhds 0)) :
    ∃ g' : Omega → ℝ, @Measurable Omega ℝ G inferInstance g' ∧ g' =ᵐ[P] g := by
  sorry
end Kyprianou.Ch06

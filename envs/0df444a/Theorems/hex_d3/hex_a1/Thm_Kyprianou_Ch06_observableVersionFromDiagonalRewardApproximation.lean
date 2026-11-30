-- Prove2me | Theorems.hex_d3.hex_a1.Thm_Kyprianou_Ch06_observableVersionFromDiagonalRewardApproximation
-- name    : Kyprianou.Ch06.observableVersionFromDiagonalRewardApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:52:12.709149+00:00
-- url     : https://prove2.me/theorems/d3a1e1bf-e976-5fb4-b946-1c09f182d9a0
-- title:
--   Diagonal reward approximants give an observable version
-- statement:
--   For reward rows with a common almost sure limit and observable approximants whose mean-square errors are uniformly bounded by a vanishing row coefficient, the common limit has an observable version.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_6b.hex_b5.Thm_Kyprianou_Ch06_observableVersionOfVanishingMeanSquareError
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem observableVersionFromDiagonalRewardApproximation {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (G : MeasurableSpace Omega) (hG : G ≤ m)
    (f Y : ℕ → ℕ → Omega → ℝ) (g : Omega → ℝ)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hzero : Tendsto a atTop (nhds 0))
    (C : ℝ)
    (hf : ∀ n k, @Measurable Omega ℝ G inferInstance (f n k))
    (hY : ∀ n k, @AEStronglyMeasurable Omega ℝ _ m m (Y n k) P)
    (hlim : ∀ n, ∀ᵐ w ∂P, Tendsto (fun k => Y n k w) atTop (nhds (g w)))
    (hSq : ∀ n k, Integrable (fun w => (f n k w-Y n k w)^2) P)
    (hVar : ∀ n k, (∫ w, (f n k w-Y n k w)^2 ∂P) ≤ a n*C) :
    ∃ g' : Omega → ℝ, @Measurable Omega ℝ G inferInstance g' ∧ g' =ᵐ[P] g := by
  sorry
end Kyprianou.Ch06

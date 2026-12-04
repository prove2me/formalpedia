-- Prove2me | Theorems.hex_7f.hex_0c.Thm_Kyprianou_Ch07_recurrentDiscreteGreenForcesAbelMassDivergenceV1
-- name    : Kyprianou.Ch07.recurrentDiscreteGreenForcesAbelMassDivergenceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:15:03.252876+00:00
-- url     : https://prove2.me/theorems/7f0c6ef1-0daa-5caf-a871-38c0ee1b1935
-- title:
--   Divergent local Green masses force tent weighted Abel divergence
-- statement:
--   If a real iid walk has infinite expected total visits to every positive neighbourhood of the origin, then the triangularly weighted real Abel reciprocal integral tends to infinity for every positive frequency radius whenever the discounts tend to one from below.
-- source:
--   Kyprianou (2006), Theorem 7.4; Abel divergence against a positive triangular test.

import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic
import Theorems.hex_ca.hex_8c.Thm_Kyprianou_Ch07_cosineIntegralOfTentWindowV1
import Theorems.hex_69.hex_7c.Thm_Kyprianou_Ch07_tentWeightedAbelResolventFromFiniteSumsV1
import Theorems.hex_f4.hex_d0.Thm_Kyprianou_Ch07_tentSpectralTermEqualsWalkTestV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.recurrentDiscreteGreenForcesAbelMassDivergenceV1
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hgreen : ∀ a : ℝ, 0 < a →
      (∑' n : ℕ, (Measure.pi (fun _ : Fin (n+1) => M)) {z | |∑ i, z i| < a}) = ⊤)
    (δ : ℝ) (hδ : 0 < δ) (r : ℕ → ℝ)
    (hr : ∀ n, 0 ≤ r n ∧ r n < 1) (hrt : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun k => ∫ θ in Icc (-δ) δ, (δ-|θ|)*((1-(r k:ℂ)*charFun M θ)⁻¹).re)
      atTop atTop := by
  sorry

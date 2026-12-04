-- Prove2me | Theorems.hex_75.hex_ea.Thm_compoundPoissonConvolutionSeriesTransformV1
-- name    : compoundPoissonConvolutionSeriesTransformV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:18:42.719228+00:00
-- url     : https://prove2.me/theorems/75eabc6a-9021-5d6a-80c8-8d213e5fdbb1
-- title:
--   Compound Poisson convolution series and exponential transform
-- statement:
--   There exists a probability measure with the compound Poisson tail series and the exact exponential transform wherever the jump transform is finite.
-- source:
--   Kyprianou Chapter 7, Lemma 7.15, marked regeneration

import Mathlib
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal Topology
set_option autoImplicit false


open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal Topology

theorem compoundPoissonConvolutionSeriesTransformV1
    (G : Measure Real) [IsProbabilityMeasure G] (lam : Real) (hLam : 0 ≤ lam) :
    ∃ M : Measure Real, IsProbabilityMeasure M ∧
      (∀ x : Real, 0 < x → (M (Ioi x)).toReal =
        Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) *
          ((convolutionPower G (n+1)) (Ioi x)).toReal) ∧
      (∀ t : Real, let z := ∫⁻ x : Real, ENNReal.ofReal (Real.exp (t*x)) ∂G
        z ≠ ⊤ → (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂ M) =
          ENNReal.ofReal (Real.exp (lam * (z.toReal-1)))) := by sorry

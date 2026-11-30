-- Prove2me | Theorems.hex_4f.hex_56.Thm_Kyprianou_Ch06_finiteMeasureNonnegativeLaplaceRegular
-- name    : Kyprianou.Ch06.finiteMeasureNonnegativeLaplaceRegular
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:01:55.29723+00:00
-- url     : https://prove2.me/theorems/4f561c5a-5f49-5a7d-825d-3b3bfdf953fc
-- title:
--   Nonnegative Laplace transform of a finite measure is holomorphic and boundary-continuous
-- statement:
--   The Laplace transform of an almost surely nonnegative random variable under a finite measure is holomorphic on the open right half-plane and continuous up to its boundary. This applies to a ladder-height marginal restricted to survival.
-- source:
--   Kyprianou (2006), Exercise 6.5; extension of Chapter 2 nonnegative-clock transform regularity to subprobability measures.

import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory ProbabilityTheory Complex Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteMeasureNonnegativeLaplaceRegular  {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → ℝ) (hm : AEMeasurable Y P) (hY : ∀ᵐ ω ∂P, 0 ≤ Y ω) :
    let F : ℂ → ℂ := fun z => ∫ ω, Complex.exp (-z * (Y ω : ℂ)) ∂P
    DiffContOnCl ℂ F {z : ℂ | 0 < z.re} := by
  sorry
end Kyprianou.Ch06

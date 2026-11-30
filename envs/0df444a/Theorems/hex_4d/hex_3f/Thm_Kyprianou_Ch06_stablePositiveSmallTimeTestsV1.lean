-- Prove2me | Theorems.hex_4d.hex_3f.Thm_Kyprianou_Ch06_stablePositiveSmallTimeTestsV1
-- name    : Kyprianou.Ch06.stablePositiveSmallTimeTestsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:07:37.041932+00:00
-- url     : https://prove2.me/theorems/4d3ff059-c82f-51b7-af82-7609dc6f175f
-- title:
--   Stable Laplace law implies vanishing positive small-time tests
-- statement:
--   Positive-side bounded continuous tests supported away from zero vanish after division by time under the stable Laplace law. Exponential tilting at t^(-1/alpha) bounds the scaled integrals.
-- source:
--   Kyprianou (2006), Chapter 6 stable supremum exercise; small-time Lévy-measure test.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

namespace Kyprianou.Ch06
theorem stablePositiveSmallTimeTestsV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (alpha : ℝ) (ha : 0 < alpha)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : ℝ), 0 ≤ lambda →
      (∫ w, Real.exp (lambda * X t w) ∂P) =
        Real.exp ((t : ℝ) * lambda ^ alpha))
    (ts : ℕ → NNReal) (htpos : ∀ n, 0 < ts n)
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (nhds 0))
    (delta : ℝ) (hd : 0 < delta)
    (f : BoundedContinuousFunction ℝ ℝ)
    (hf : ∀ x, 0 ≤ f x) (hzero : ∀ x, x ≤ delta → f x = 0) :
    Tendsto (fun n => (ts n : ℝ)⁻¹ * ∫ w, f (X (ts n) w) ∂P)
      atTop (nhds 0) := by
  sorry
end Kyprianou.Ch06

-- Prove2me | Theorems.hex_d9.hex_3b.Thm_Kyprianou_Ch06_WorkerC_nonnegativeIndependentFineSumsDeterministic
-- name    : Kyprianou.Ch06.WorkerC.nonnegativeIndependentFineSumsDeterministic
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:02:49.213142+00:00
-- url     : https://prove2.me/theorems/d93b3d46-88f7-5c76-913d-b6c18698ff00
-- title:
--   Independent fine nonnegative sums with zero quadratic variation are deterministic
-- statement:
--   A square-integrable total of independent nonnegative increments on every finite partition, with almost surely vanishing sums of squared increments, is almost surely its expectation.
-- source:
--   Kyprianou (2006), Theorem 6.8; deterministic continuous occupation in local-time coordinates.

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
set_option autoImplicit false

/-- A square-integrable nonnegative total admitting independent
nonnegative fine partitions with vanishing quadratic sums is deterministic. -/

theorem Kyprianou.Ch06.WorkerC.nonnegativeIndependentFineSumsDeterministic {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ)
    (D : (n : ℕ) → Fin (n+1) → Ω → ℝ)
    (hZ : MemLp Z 2 P)
    (hm : ∀ n i, AEMeasurable (D n i) P)
    (hn : ∀ᵐ w ∂P, ∀ n i, 0 ≤ D n i w)
    (hs : ∀ᵐ w ∂P, ∀ n, ∑ i, D n i w = Z w)
    (hi : ∀ n, iIndepFun (D n) P)
    (hq : ∀ᵐ w ∂P, Tendsto (fun n => ∑ i, (D n i w)^2) atTop (𝓝 0)) :
    ∀ᵐ w ∂P, Z w = ∫ v, Z v ∂P := by
  sorry

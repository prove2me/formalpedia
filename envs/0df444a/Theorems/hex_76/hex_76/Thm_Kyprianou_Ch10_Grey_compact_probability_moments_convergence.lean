-- Prove2me | Theorems.hex_76.hex_76.Thm_Kyprianou_Ch10_Grey_compact_probability_moments_convergence
-- name    : Kyprianou.Ch10.Grey.compact_probability_moments_convergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:37:12.050267+00:00
-- url     : https://prove2.me/theorems/76767bc1-684a-5e06-91e0-0fd40d892a2b
-- title:
--   Convergence of compact determining moments yields weak convergence
-- statement:
--   Compactness gives an ultrafilter cluster law, and the limiting moments identify the same law along every refining ultrafilter.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prokhorov

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

theorem Kyprianou.Ch10.Grey.compact_probability_moments_convergence {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X] 
    (g : C(X,ℝ)) (hg : Function.Injective g) (P : ι → ProbabilityMeasure X)
    (l : Filter ι) [NeBot l] (a : ℕ → ℝ)
    (h : ∀ n : ℕ, Tendsto (fun t => ∫ x, g x ^ n ∂(P t : Measure X)) l (nhds (a n))) :
    ∃ Q : ProbabilityMeasure X, Tendsto P l (nhds Q) ∧
      ∀ n : ℕ, (∫ x, g x ^ n ∂(Q : Measure X)) = a n := by sorry

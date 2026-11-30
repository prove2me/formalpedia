-- Prove2me | Theorems.hex_4e.hex_ab.Thm_Kyprianou_Ch06_terminalSingleCellMeshIntegralLimit
-- name    : Kyprianou.Ch06.terminalSingleCellMeshIntegralLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:22:37.581137+00:00
-- url     : https://prove2.me/theorems/4eab602e-e68e-532c-b9a7-8acc86ce7689
-- title:
--   Dominated convergence of a single-cell terminal mesh reward
-- statement:
--   If each positive mesh has almost surely only one possibly nonzero reward in [0,1], each term is measurable, and the total and chronological rewards converge almost surely to the same limit, the sums of expected rewards converge to the chronological expectation limit.
-- source:
--   Kyprianou (2006), Chapter 6 terminal inverse-local-time mesh.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem terminalSingleCellMeshIntegralLimit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℝ → ℕ → Ω → ℝ)
    (R : NNReal → Ω → ℝ) (f : Ω → ℝ) (m : ℝ)
    (hA : ∀ h : ℝ, 0 < h → ∀ n : ℕ, AEStronglyMeasurable (A h n) P)
    (hcell : ∀ h : ℝ, 0 < h → ∀ᵐ w ∂P, ∃ n : ℕ,
      0 ≤ A h n w ∧ A h n w ≤ 1 ∧ ∀ k ≠ n, A h k w = 0)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun h : ℝ => ∑' n : ℕ, A h n w)
      (nhdsWithin 0 (Ioi 0)) (nhds (f w)))
    (hR : ∀ t : NNReal, AEStronglyMeasurable (R t) P)
    (hRb : ∀ t : NNReal, ∀ᵐ w ∂P, ‖R t w‖ ≤ 1)
    (hRlim : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => R t w) atTop (nhds (f w)))
    (hChrono : Tendsto (fun t : NNReal => ∫ w, R t w ∂P) atTop (nhds m)) :
    Tendsto (fun h : ℝ => ∑' n : ℕ, ∫ w, A h n w ∂P)
      (nhdsWithin 0 (Ioi 0)) (nhds m) := by
  sorry
end Kyprianou.Ch06

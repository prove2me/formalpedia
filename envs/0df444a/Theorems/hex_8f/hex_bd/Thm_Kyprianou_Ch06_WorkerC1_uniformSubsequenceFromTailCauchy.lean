-- Prove2me | Theorems.hex_8f.hex_bd.Thm_Kyprianou_Ch06_WorkerC1_uniformSubsequenceFromTailCauchy
-- name    : Kyprianou.Ch06.WorkerC1.uniformSubsequenceFromTailCauchy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:22:39.78268+00:00
-- url     : https://prove2.me/theorems/8fbddb80-2316-5a22-8c52-488c2cae9e57
-- title:
--   Almost surely uniform subsequence from uniform tail Cauchy estimates
-- statement:
--   A sequence of real random functions which is uniformly Cauchy in probability over its entire index set has a deterministic subsequence converging almost surely uniformly to a real random function.
-- source:
--   Borel-Cantelli subsequence extraction and summable tail bounds.

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.uniformSubsequenceFromTailCauchy
    {Omega I : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (Z : Nat → I → Omega → Real)
    (hTail : ∀ e p : Real, 0 < e → 0 < p → ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m →
      P {w | ∃ t : I, e < dist (Z n t w) (Z m t w)} ≤ ENNReal.ofReal p) :
    ∃ (k : Nat → Nat) (L : I → Omega → Real), StrictMono k ∧
      ∀ᵐ w ∂P, ∀ e : Real, 0 < e → ∃ N : Nat, ∀ n ≥ N, ∀ t : I,
        dist (Z (k n) t w) (L t w) < e := by
  sorry

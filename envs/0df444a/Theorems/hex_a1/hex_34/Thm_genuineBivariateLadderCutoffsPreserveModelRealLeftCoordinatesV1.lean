-- Prove2me | Theorems.hex_a1.hex_34.Thm_genuineBivariateLadderCutoffsPreserveModelRealLeftCoordinatesV1
-- name    : genuineBivariateLadderCutoffsPreserveModelRealLeftCoordinatesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:00:10.744382+00:00
-- url     : https://prove2.me/theorems/a1342f9d-43c5-548f-bffc-0fc6ff00496a
-- title:
--   Model ladder prefixes preserve real left coordinates
-- statement:
--   For a genuine bivariate subordinator starting at zero, almost every model path has monotone right-continuous real coordinate prefixes held constant after each cutoff. At any positive label up to its cutoff, both left coordinates agree with the corresponding unclipped real left limits.
-- source:
--   Kyprianou (2006), Exercise 7.5, chronological model crossing certificate.

import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false
open Set Filter MeasureTheory Kyprianou.Ch06

theorem genuineBivariateLadderCutoffsPreserveModelRealLeftCoordinatesV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : NNReal → Ω → NNReal × NNReal) (hZ : IsBivariateSubordinator P Z)
    (hZero : ∀ w, Z 0 w = (0,0)) :
    let f (w : Ω) (s : NNReal) : ℝ := (Z s w).1
    let g (w : Ω) (s : NNReal) : ℝ := (Z s w).2
    ∀ᵐ w ∂P, ∀ b : NNReal,
      Monotone (fun s => f w (min s b)) ∧ Monotone (fun s => g w (min s b)) ∧
      g w (min 0 b) = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => f w (min s b)) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => g w (min s b)) (Ici t) t) ∧
      (∀ s : NNReal, 0 < s → s ≤ b →
        Function.leftLim (fun t => f w (min t b)) s = Function.leftLim (f w) s ∧
        Function.leftLim (fun t => g w (min t b)) s = Function.leftLim (g w) s) := by
  sorry

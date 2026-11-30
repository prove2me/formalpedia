-- Prove2me | Theorems.hex_84.hex_89.Thm_Kyprianou_Ch05_WorkerF_zeroAtomFromPositiveTailConvergence
-- name    : Kyprianou.Ch05.WorkerF.zeroAtomFromPositiveTailConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:23:33.865673+00:00
-- url     : https://prove2.me/theorems/84898170-b51c-48e9-8237-a64a27a71461
-- title:
--   zeroAtomFromPositiveTailConvergence
-- statement:
--   Positive-threshold tail convergence and absence of nonpositive mass in the limiting probability measure force every nonnegative zero-atom contribution bounded by the complementary tails to converge to zero.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.zeroAtomFromPositiveTailConvergence
    (G : Measure ℝ) [IsProbabilityMeasure G] (p : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (hG : G (Iic 0) = 0)
    (hn : ∀ᶠ x in atTop, 0 ≤ p x)
    (hb : ∀ u : ℝ, 0 < u → ∀ᶠ x in atTop, p x ≤ 1-R u x)
    (ht : ∀ u : ℝ, 0 < u → Tendsto (R u) atTop (nhds ((G (Ioi u)).toReal))) :
    Tendsto p atTop (nhds 0) := by
  sorry

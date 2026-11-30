-- Prove2me | Theorems.hex_60.hex_90.Thm_Kyprianou_Ch05_WorkerF_creepingNearOneFiniteActivity
-- name    : Kyprianou.Ch05.WorkerF.creepingNearOneFiniteActivity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:23:50.8632+00:00
-- url     : https://prove2.me/theorems/609055b8-c2c7-468c-8241-9bc83c264430
-- title:
--   creepingNearOneFiniteActivity
-- statement:
--   Finite jump activity bounds the jump contribution by a constant times the cumulative potential. The mass balance and zero cumulative mass at the origin squeeze the creeping probability to one.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.WorkerF.creepingNearOneFiniteActivity
    (V Pi : Measure ℝ) [IsFiniteMeasure V] (eta : ℝ) (he : 0 ≤ eta)
    (p : ℝ → ℝ) (hp : ∀ x, 0 < x → 0 ≤ p x ∧ p x ≤ 1)
    (hV : V (Iic 0) = 0) (hPi : Pi (Ioi 0) ≠ ⊤)
    (hbal : ∀ x, 0 < x → ENNReal.ofReal (p x) +
      jumpPotentialKernel V Pi x (Ioi 0) (Icc 0 x) +
      ENNReal.ofReal eta * V (Iic x) = 1) :
    Tendsto p (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  sorry

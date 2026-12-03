-- Prove2me | Theorems.hex_c0.hex_77.Thm_commonJointRestartLawOnMarkedCrossingsV8
-- name    : commonJointRestartLawOnMarkedCrossingsV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:33:35.93337+00:00
-- url     : https://prove2.me/theorems/c077468a-27d8-531b-91be-aa8fa1c02bc2
-- title:
--   Common future path and unused-mark law across a marked crossing partition
-- statement:
--   If the selected restart index is determined by past marks and a path survival event, each conditional shifted-path law is the same, and the unused marks are independent with a common law, then the path and unused stream at the selected surviving index have the product of those common laws, multiplied by the selection probability.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked clock regeneration

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Process.Basic
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem commonJointRestartLawOnMarkedCrossingsV8
    {Ω A B C Y : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (past : Nat → Ω → A) (unused : Nat → Ω → B) (path : Ω → C) (shift : Nat → C → Y)
    (hPast : ∀ n, Measurable (past n)) (hUnused : ∀ n, Measurable (unused n)) (hPath : Measurable path)
    (hShift : ∀ n, Measurable (shift n))
    (hM : ∀ n, IndepFun (past n) (unused n) P)
    (hX : ∀ n, IndepFun (fun w => (past n w,unused n w)) path P)
    (S : Nat → Set A) (hS : ∀ n, MeasurableSet (S n))
    (T : Nat → Set C) (hT : ∀ n, MeasurableSet (T n))
    (μ : Measure Y) (ν : Measure B)
    (hν : ∀ n, Measure.map (unused n) P = ν)
    (hShiftLaw : ∀ n, Measure.map (shift n ∘ path) (P.restrict (path ⁻¹' T n)) =
      (P (path ⁻¹' T n)) • μ)
    (hDisj : Pairwise (fun n m => Disjoint
      ((past n) ⁻¹' S n ∩ path ⁻¹' T n) ((past m) ⁻¹' S m ∩ path ⁻¹' T m)))
    (restart : Ω → Y × B) (hRestart : Measurable restart)
    (hEq : ∀ n w, past n w ∈ S n → path w ∈ T n →
      restart w = (shift n (path w),unused n w)) :
    let C' (n : Nat) := (past n) ⁻¹' S n ∩ path ⁻¹' T n
    Measure.map restart (P.restrict (⋃ n, C' n)) = (P (⋃ n, C' n)) • (μ.prod ν) := by sorry

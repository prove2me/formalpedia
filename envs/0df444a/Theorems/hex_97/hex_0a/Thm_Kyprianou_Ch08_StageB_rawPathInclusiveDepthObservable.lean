-- Prove2me | Theorems.hex_97.hex_0a.Thm_Kyprianou_Ch08_StageB_rawPathInclusiveDepthObservable
-- name    : Kyprianou.Ch08.StageB.rawPathInclusiveDepthObservable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:04:30.578452+00:00
-- url     : https://prove2.me/theorems/970a2746-0094-575c-b573-996655204274
-- title:
--   Countable raw-path observable of inclusive infimum depth
-- statement:
--   There is a measurable real function of a raw coordinate path and a real horizon giving minus its running infimum through that inclusive horizon on every right-continuous path started at zero and bounded below on finite horizons.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- A countably constructed raw-path observable gives the depth down to an
    inclusive horizon for every applicable right-continuous path. -/

theorem Kyprianou.Ch08.StageB.rawPathInclusiveDepthObservable :
    ∃ G : (ℝ≥0 → ℝ) × ℝ → ℝ, Measurable G ∧
      ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ T : ℝ≥0, BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = f t}) →
        ∀ R : ℝ, G (f,R) = -sInf {y : ℝ | ∃ t : ℝ≥0, t ≤ R.toNNReal ∧ y = f t} := by sorry

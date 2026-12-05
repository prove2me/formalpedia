-- Prove2me | Theorems.hex_6a.hex_03.Thm_Kyprianou_Ch08_StageB_raw_measurable_immediate_strict_up
-- name    : Kyprianou.Ch08.StageB.raw_measurable_immediate_strict_up
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:34:50.571603+00:00
-- url     : https://prove2.me/theorems/6a039eda-da37-5c66-b265-730489ee3537
-- title:
--   A raw measurable test for immediate strict upward crossing
-- statement:
--   On continuous real-valued paths, arbitrarily early strictly positive values can be detected by a single measurable event of the raw evaluation path space.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch06

/-- Immediate strict positivity on continuous paths has a raw-product
measurable version by testing a countable dense set of probes. -/

theorem Kyprianou.Ch08.StageB.raw_measurable_immediate_strict_up (S : Set ℝ≥0) (hS : S.Countable) (hD : Dense S) :
    ∃ A : Set (ℝ≥0 → ℝ), MeasurableSet A ∧
      ∀ f : ℝ≥0 → ℝ, Continuous f → (f ∈ A ↔
        ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ 0 < f t) := by sorry

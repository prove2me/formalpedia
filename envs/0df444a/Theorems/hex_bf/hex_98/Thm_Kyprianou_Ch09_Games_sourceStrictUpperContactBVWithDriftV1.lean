-- Prove2me | Theorems.hex_bf.hex_98.Thm_Kyprianou_Ch09_Games_sourceStrictUpperContactBVWithDriftV1
-- name    : Kyprianou.Ch09.Games.sourceStrictUpperContactBVWithDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:54:22.703749+00:00
-- url     : https://prove2.me/theorems/bf98c21f-885a-548a-aa44-2685c5b37ab4
-- title:
--   Source bounded-variation first upward contact under positive drift
-- statement:
--   For the actual bounded-variation source process drifting to positive infinity, the shifted strict upward entrance is admissible and finite. From below it lands at the level and remains below through contact; from strictly above it is zero.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_4a.hex_43.Thm_Kyprianou_Ch09_B1_sourceFirstUpperContactWithoutDriftV1
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1
set_option autoImplicit false

/-- The actual strict writer clock is a stopping time, and a finite crossing
from below contacts the barrier. Escape to positive infinity makes it finite. -/

theorem Kyprianou.Ch09.Games.sourceStrictUpperContactBVWithDriftV1 {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hDrift : ∀ᵐ w ∂P, Tendsto (fun t : ℝ≥0 => X t w) atTop atTop)
    (x a : ℝ) :
    let σ := firstStrictAbove (fun t w => x + X t w) a
    AdmissibleStop F σ ∧
      (∀ᵐ w ∂P, σ w ≠ ⊤) ∧
      (∀ᵐ w ∂P, (x ≤ a →
        (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ w → x + X t w ≤ a) ∧
        (∀ t : ℝ≥0, σ w = (t : WithTop ℝ≥0) → x + X t w = a)) ∧
        (a < x → σ w = 0)) := by sorry

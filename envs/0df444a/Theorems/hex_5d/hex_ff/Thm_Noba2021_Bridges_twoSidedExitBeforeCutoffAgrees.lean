-- Prove2me | Theorems.hex_5d.hex_ff.Thm_Noba2021_Bridges_twoSidedExitBeforeCutoffAgrees
-- name    : Noba2021.Bridges.twoSidedExitBeforeCutoffAgrees
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:40:02.446433+00:00
-- url     : https://prove2.me/theorems/5dff07b1-b437-54f5-8a00-916c760b5d84
-- title:
--   Two-sided exit discount agrees on paths that coincide before the cutoff
-- statement:
--   If either path exits before the independent cut, the winning passage time and discounted payoff match exactly, including tied clocks.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_11.hex_61.Thm_Noba2021_Bridges_passageAgreesBeforeCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.twoSidedExitBeforeCutoffAgrees (Y Z : ℝ≥0 → ℝ) (a q : ℝ) (s : WithTop ℝ≥0)
    (h : ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<s → Y t=Z t) :
    let U (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => p t) a ()
    let D (p : ℝ≥0 → ℝ) := firstBelow (fun t (_ : Unit) => p t) 0 ()
    (min (U Y) (D Y)<s ↔ min (U Z) (D Z)<s) ∧
    (min (U Y) (D Y)<s →
      (if U Y<D Y then disc q (U Y) else 0)=(if U Z<D Z then disc q (U Z) else 0) ∧
      (if D Y<U Y then disc q (D Y) else 0)=(if D Z<U Z then disc q (D Z) else 0)) := by sorry

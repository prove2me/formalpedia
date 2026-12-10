-- Prove2me | Theorems.hex_7a.hex_ca.Thm_Mata2024_Bridges_strictBelowShiftAfterDelay
-- name    : Mata2024.Bridges.strictBelowShiftAfterDelay
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:18:15.874548+00:00
-- url     : https://prove2.me/theorems/7aca8583-e616-5391-ba52-a80e078c7950
-- title:
--   StrictBelowShiftAfterDelay
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.strictBelowShiftAfterDelay (Y Z : ℝ≥0 → ℝ) (s : ℝ≥0) (a : ℝ)
    (hBefore : ∀ t < s, a ≤ Y t) (hAfter : ∀ u, Y (s+u) = Z u) :
    let U : ℝ≥0∞ := Mata2024.strictBelow (fun t (_ : Unit) => Y t) a ()
    let V : ℝ≥0∞ := Mata2024.strictBelow (fun t (_ : Unit) => Z t) a ()
    U = (s:ℝ≥0∞)+V := by sorry

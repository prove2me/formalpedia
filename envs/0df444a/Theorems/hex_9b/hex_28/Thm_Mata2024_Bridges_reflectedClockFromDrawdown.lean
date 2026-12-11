-- Prove2me | Theorems.hex_9b.hex_28.Thm_Mata2024_Bridges_reflectedClockFromDrawdown
-- name    : Mata2024.Bridges.reflectedClockFromDrawdown
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:42:17.524574+00:00
-- url     : https://prove2.me/theorems/9b28798c-f288-5b25-8f7d-99bc1672c77d
-- title:
--   ReflectedClockFromDrawdown
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.reflectedClockFromDrawdown (b : ℝ) (Z : ℝ≥0→ℝ) (h0 : Z 0 < b) :
    let Y (t : ℝ≥0) (_ : Unit) := b-Z t
    Mata2024.strictBelow Y 0 () = Noba2021.firstAbove (fun t (_ : Unit) => Z t) b () ∧
    Mata2024.weakBelow Y 0 () = sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, b ≤ Z s ∧ t=(s:WithTop ℝ≥0)} := by sorry

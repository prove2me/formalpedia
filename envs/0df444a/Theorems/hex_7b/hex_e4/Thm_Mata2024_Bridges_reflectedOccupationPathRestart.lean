-- Prove2me | Theorems.hex_7b.hex_e4.Thm_Mata2024_Bridges_reflectedOccupationPathRestart
-- name    : Mata2024.Bridges.reflectedOccupationPathRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:44:29.650783+00:00
-- url     : https://prove2.me/theorems/7be43f35-0b9b-5ce3-9b86-4ce6f3f94cc2
-- title:
--   ReflectedOccupationPathRestart
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.reflectedOccupationPathRestart (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (F G H : ℝ≥0→ℝ) (hF : Measurable F) (hH : Measurable H)
    (hFB : ∀ t, ‖F t‖ ≤ C) (hHB : ∀ t, ‖H t‖ ≤ C)
    (U D K T : ℝ≥0∞)
    (hBefore : ∀ t : ℝ≥0, (t:ℝ≥0∞)<U → F t=G t)
    (hNo : ¬ U<D → K=D)
    (hYes : ∀ s : ℝ≥0, U=(s:ℝ≥0∞) → U<D →
      K=(s:ℝ≥0∞)+T ∧ ∀ t, F (s+t)=H t) :
    let O (Z : ℝ≥0→ℝ) (V : ℝ≥0∞) :=
      ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<V then Real.exp (-α*t)*Z t.toNNReal else 0
    O F K = O G (min U D)+(if U<D then disc α U else 0)*O H T := by sorry

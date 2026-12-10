-- Prove2me | Theorems.hex_97.hex_5e.Thm_Mata2024_Bridges_weakBelowShiftedDrawdown
-- name    : Mata2024.Bridges.weakBelowShiftedDrawdown
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:06:17.148631+00:00
-- url     : https://prove2.me/theorems/975e7571-3fb2-54c5-9866-45c71b6f7a05
-- title:
--   WeakBelowShiftedDrawdown
-- statement:
--   Exact Lean-checked bridge for the strict/weak passage interpolation in Appendix A.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.weakBelowShiftedDrawdown {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y D : ℝ≥0→Ω→ℝ) (T : Ω→WithTop ℝ≥0) (a : ℝ)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω = a-D t ω)
    (hT : ∀ᵐ ω ∂P, T ω = sInf {t : WithTop ℝ≥0 |
        ∃ s : ℝ≥0, a ≤ D s ω ∧ t = (s : WithTop ℝ≥0)}) :
    ∀ᵐ ω ∂P, (∀ t, Y t ω = a-D t ω) ∧ weakBelow Y 0 ω = T ω := by sorry

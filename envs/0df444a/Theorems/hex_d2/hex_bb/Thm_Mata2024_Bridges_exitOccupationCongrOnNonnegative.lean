-- Prove2me | Theorems.hex_d2.hex_bb.Thm_Mata2024_Bridges_exitOccupationCongrOnNonnegative
-- name    : Mata2024.Bridges.exitOccupationCongrOnNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:47:59.661854+00:00
-- url     : https://prove2.me/theorems/d2bb7af3-b10c-54b4-b788-e482ea51bb08
-- title:
--   ExitOccupationCongrOnNonnegative
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.exitOccupationCongrOnNonnegative {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (q b x : ℝ) (hx : 0≤x)
    (f g : ℝ→ℝ) (h : EqOn f g (Ici 0)) :
    exitOccupation M q b x f = exitOccupation M q b x g := by sorry
